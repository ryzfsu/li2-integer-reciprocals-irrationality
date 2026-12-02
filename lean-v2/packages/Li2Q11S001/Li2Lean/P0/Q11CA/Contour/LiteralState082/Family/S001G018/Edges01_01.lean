/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G018.Coordinates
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
def q11EdgeS001G018082P01U : Rat := ((5075853088169031501023 : Rat) / 2505039816890648322500)
def q11EdgeS001G018082P01LogArgument : Rat := ((25830357832065716046957936066386088450046529 : Rat) / 6275224484207532876625471754372064006250000)
def q11EdgeS001G018082P01AtanArgument : Rat := ((5075853088169031501023 : Rat) / 257047192925000000000)
theorem q11EdgeS001G018082P01U_exact : q11EdgeS001G018082X - pinnedEdge 1 = q11EdgeS001G018082P01U := by
  have hBridge1 : q11EdgeS001G018082X = N3.frac (12030486039006049243921) (5010079633781296645000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2505039816890648322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030486039006049243921 : Int) * 32 - (12 : Int) * 5010079633781296645000) * (2505039816890648322500 : Int) = (5075853088169031501023 : Int) * 5010079633781296645000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G018082X - pinnedEdge 1) = N3.frac (5075853088169031501023) (2505039816890648322500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G018082P01U = N3.frac (5075853088169031501023) (2505039816890648322500) := rfl
  have hInt9 : (2505039816890648322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2505039816890648322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5075853088169031501023 : Int) * 2505039816890648322500 = (5075853088169031501023 : Int) * 2505039816890648322500 := rfl
  have hBridge12 : (q11EdgeS001G018082X - pinnedEdge 1) = q11EdgeS001G018082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G018082P01LogArgument_exact : q11EdgeS001G018082P01U ^ 2 + q11EdgeS001G018082Y ^ 2 = q11EdgeS001G018082P01LogArgument := by
  have hBridge1 : q11EdgeS001G018082P01U = N3.frac (5075853088169031501023) (2505039816890648322500) := rfl
  have hInt2 : (2505039816890648322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2505039816890648322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6275224484207532876625471754372064006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5075853088169031501023 : Int) * (5075853088169031501023 : Int) * (6275224484207532876625471754372064006250000 : Int) = (25764284572675093876902311066386088450046529 : Int) * 2505039816890648322500 * 2505039816890648322500 := rfl
  have hBridge6 : (q11EdgeS001G018082P01U * q11EdgeS001G018082P01U) = N3.frac (25764284572675093876902311066386088450046529) (6275224484207532876625471754372064006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P01U ^ 2) = (q11EdgeS001G018082P01U * q11EdgeS001G018082P01U) := pow_two q11EdgeS001G018082P01U
  have hBridge8 : (q11EdgeS001G018082P01U ^ 2) = N3.frac (25764284572675093876902311066386088450046529) (6275224484207532876625471754372064006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082Y = N3.frac (102818877170000000) (1002015926756259329) := rfl
  have hInt10 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1004035917473205260260075480699530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (102818877170000000 : Int) * (102818877170000000 : Int) * (1004035917473205260260075480699530241 : Int) = (10571721502499547208900000000000000 : Int) * 1002015926756259329 * 1002015926756259329 := rfl
  have hBridge14 : (q11EdgeS001G018082Y * q11EdgeS001G018082Y) = N3.frac (10571721502499547208900000000000000) (1004035917473205260260075480699530241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G018082Y ^ 2) = (q11EdgeS001G018082Y * q11EdgeS001G018082Y) := pow_two q11EdgeS001G018082Y
  have hBridge16 : (q11EdgeS001G018082Y ^ 2) = N3.frac (10571721502499547208900000000000000) (1004035917473205260260075480699530241) := hBridge15.trans hBridge14
  have hInt17 : (6275224484207532876625471754372064006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1004035917473205260260075480699530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6275224484207532876625471754372064006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25764284572675093876902311066386088450046529 : Int) * 1004035917473205260260075480699530241 + (10571721502499547208900000000000000 : Int) * 6275224484207532876625471754372064006250000) * (6275224484207532876625471754372064006250000 : Int) = (25830357832065716046957936066386088450046529 : Int) * 6275224484207532876625471754372064006250000 * 1004035917473205260260075480699530241 := rfl
  have hBridge21 : ((q11EdgeS001G018082P01U ^ 2) + (q11EdgeS001G018082Y ^ 2)) = N3.frac (25830357832065716046957936066386088450046529) (6275224484207532876625471754372064006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G018082P01LogArgument = N3.frac (25830357832065716046957936066386088450046529) (6275224484207532876625471754372064006250000) := rfl
  have hInt23 : (6275224484207532876625471754372064006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6275224484207532876625471754372064006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25830357832065716046957936066386088450046529 : Int) * 6275224484207532876625471754372064006250000 = (25830357832065716046957936066386088450046529 : Int) * 6275224484207532876625471754372064006250000 := rfl
  have hBridge26 : ((q11EdgeS001G018082P01U ^ 2) + (q11EdgeS001G018082Y ^ 2)) = q11EdgeS001G018082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G018082P01AtanArgument_exact : q11EdgeS001G018082P01U / q11EdgeS001G018082Y = q11EdgeS001G018082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G018082P01U = N3.frac (5075853088169031501023) (2505039816890648322500) := rfl
  have hBridge2 : q11EdgeS001G018082Y = N3.frac (102818877170000000) (1002015926756259329) := rfl
  have hInt3 : (2505039816890648322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (257047192925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102818877170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5075853088169031501023 : Int) * 1002015926756259329 * (257047192925000000000 : Int) = (5075853088169031501023 : Int) * 2505039816890648322500 * (102818877170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G018082P01U / q11EdgeS001G018082Y) = N3.frac (5075853088169031501023) (257047192925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G018082P01AtanArgument = N3.frac (5075853088169031501023) (257047192925000000000) := rfl
  have hInt10 : (257047192925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (257047192925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5075853088169031501023 : Int) * 257047192925000000000 = (5075853088169031501023 : Int) * 257047192925000000000 := rfl
  have hBridge13 : (q11EdgeS001G018082P01U / q11EdgeS001G018082Y) = q11EdgeS001G018082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G018082P01LogK : Int := 2
def q11EdgeS001G018082P01LogDown : Rat := ((1131464653473 : Rat) / 1099511627776)
def q11EdgeS001G018082P01LogUp : Rat := ((565732326737 : Rat) / 549755813888)
def q11EdgeS001G018082P01LogY : Rat := ((31953025697 : Rat) / 2230976281249)
theorem q11EdgeS001G018082P01LogK_exact : logRed q11EdgeS001G018082P01LogArgument = q11EdgeS001G018082P01LogK := by
  have hBridge1 : q11EdgeS001G018082P01LogArgument = N3.frac (25830357832065716046957936066386088450046529) (6275224484207532876625471754372064006250000) := rfl
  have hInt2 : (6275224484207532876625471754372064006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3066397734973317919965404031232472183024431 : Int) * 25830357832065716046957936066386088450046529 + (12622042597699860321579795202738230409480623 : Int) * 6275224484207532876625471754372064006250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G018082P01LogArgument.num = (25830357832065716046957936066386088450046529 : Int) ∧ q11EdgeS001G018082P01LogArgument.den = (6275224484207532876625471754372064006250000 : Nat) := N3.canonical hInt2 (-3066397734973317919965404031232472183024431) (12622042597699860321579795202738230409480623) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25830357832065716046957936066386088450046529 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25830357832065716046957936066386088450046529 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25830357832065716046957936066386088450046529 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6275224484207532876625471754372064006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6275224484207532876625471754372064006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6275224484207532876625471754372064006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6275224484207532876625471754372064006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25830357832065716046957936066386088450046529 : Int) * 1 * (25100897936830131506501887017488256025000000 : Int) = (25830357832065716046957936066386088450046529 : Int) * 6275224484207532876625471754372064006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G018082P01LogArgument / pow2z (2 : Int)) = N3.frac (25830357832065716046957936066386088450046529) (25100897936830131506501887017488256025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25100897936830131506501887017488256025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25100897936830131506501887017488256024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25830357832065716046957936066386088450046529 : Int) * 3 ≤ (4 : Int) * 25100897936830131506501887017488256025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22912518251123377885133739870794758749860413 rfl
  have hBridge42 : (q11EdgeS001G018082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25100897936830131506501887017488256025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25100897936830131506501887017488256024999999 rfl
  have hInt45 : (2 : Int) * 25100897936830131506501887017488256025000000 ≤ (25830357832065716046957936066386088450046529 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27289277622536885127870034164181753300139587 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G018082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G018082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G018082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25830357832065716046957936066386088450046529 : Int) - (Nat.log2 6275224484207532876625471754372064006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G018082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G018082P01LogDown_exact : rdn (q11EdgeS001G018082P01LogArgument / pow2z q11EdgeS001G018082P01LogK) = q11EdgeS001G018082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G018082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G018082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G018082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P01LogArgument = N3.frac (25830357832065716046957936066386088450046529) (6275224484207532876625471754372064006250000) := rfl
  have hInt10 : (6275224484207532876625471754372064006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25830357832065716046957936066386088450046529 : Int) * 1 * (25100897936830131506501887017488256025000000 : Int) = (25830357832065716046957936066386088450046529 : Int) * 6275224484207532876625471754372064006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P01LogArgument / pow2z q11EdgeS001G018082P01LogK) = N3.frac (25830357832065716046957936066386088450046529) (25100897936830131506501887017488256025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25100897936830131506501887017488256025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1131464653473 : Int) * 25100897936830131506501887017488256025000000 ≤ (25830357832065716046957936066386088450046529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14480510324547296690559415218442538903789504 rfl
  have hInt18 : (25830357832065716046957936066386088450046529 : Int) * 1099511627776 < ((1131464653473 : Int)+1) * 25100897936830131506501887017488256025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10620387612282834815942471799045717121210495 rfl
  have hBridge19 : (rdn (q11EdgeS001G018082P01LogArgument / pow2z q11EdgeS001G018082P01LogK)) = N3.frac (1131464653473) 1099511627776 := root129_rdn_cert (1131464653473 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G018082P01LogDown = N3.frac (1131464653473) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1131464653473 : Int) * 1099511627776 = (1131464653473 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G018082P01LogArgument / pow2z q11EdgeS001G018082P01LogK)) = q11EdgeS001G018082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G018082P01LogUp_exact : rup (q11EdgeS001G018082P01LogArgument / pow2z q11EdgeS001G018082P01LogK) = q11EdgeS001G018082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G018082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G018082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G018082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P01LogArgument = N3.frac (25830357832065716046957936066386088450046529) (6275224484207532876625471754372064006250000) := rfl
  have hInt10 : (6275224484207532876625471754372064006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25830357832065716046957936066386088450046529 : Int) * 1 * (25100897936830131506501887017488256025000000 : Int) = (25830357832065716046957936066386088450046529 : Int) * 6275224484207532876625471754372064006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P01LogArgument / pow2z q11EdgeS001G018082P01LogK) = N3.frac (25830357832065716046957936066386088450046529) (25100897936830131506501887017488256025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25100897936830131506501887017488256025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1131464653474 : Int)-1) * 25100897936830131506501887017488256025000000 < (25830357832065716046957936066386088450046529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14480510324547296690559415218442538903789503 rfl
  have hInt18 : (25830357832065716046957936066386088450046529 : Int) * 1099511627776 ≤ (1131464653474 : Int) * 25100897936830131506501887017488256025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10620387612282834815942471799045717121210496 rfl
  have hBridge19 : (rup (q11EdgeS001G018082P01LogArgument / pow2z q11EdgeS001G018082P01LogK)) = N3.frac (1131464653474) 1099511627776 := root129_rup_cert (1131464653474 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G018082P01LogUp = N3.frac (565732326737) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1131464653474 : Int) * 549755813888 = (565732326737 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G018082P01LogArgument / pow2z q11EdgeS001G018082P01LogK)) = q11EdgeS001G018082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G018082P01LogY_exact : logCoordinate q11EdgeS001G018082P01LogDown = q11EdgeS001G018082P01LogY := by
  have hBridge1 : q11EdgeS001G018082P01LogDown = N3.frac (1131464653473) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1131464653473 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (31953025697 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G018082P01LogDown - (1 : Rat)) = N3.frac (31953025697) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1131464653473 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2230976281249 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G018082P01LogDown + (1 : Rat)) = N3.frac (2230976281249) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31953025697 : Int) * 1099511627776 * (2230976281249 : Int) = (31953025697 : Int) * 1099511627776 * (2230976281249 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G018082P01LogDown - (1 : Rat)) / (q11EdgeS001G018082P01LogDown + (1 : Rat))) = N3.frac (31953025697) (2230976281249) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G018082P01LogDown = ((q11EdgeS001G018082P01LogDown - (1 : Rat)) / (q11EdgeS001G018082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G018082P01LogDown = N3.frac (31953025697) (2230976281249) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G018082P01LogY = N3.frac (31953025697) (2230976281249) := rfl
  have hInt23 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31953025697 : Int) * 2230976281249 = (31953025697 : Int) * 2230976281249 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G018082P01LogDown = q11EdgeS001G018082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G018082P01LogH0 : Rat := ((10584795416048378277711616965655895304457463162346255486556903468621231251353729193621681832000729789691764564886494839172111468 : Rat) / 10584071615273917158536098257270589064352494348679646465994920119244145515672255498133261300880044053653395703026217106425003465)
def q11EdgeS001G018082P01LogH1 : Rat := ((708916469753800588810609221984154263438312364486933634292875530106776425658142646448013244502645783267 : Rat) / 2126487644112378579801551175616677233646273024148431837594319691185282890942570710007188043685140003465)
def q11EdgeS001G018082P01LogH2 : Rat := ((85460728926987048667839029052810484313791797866752342380749055169721122991968 : Rat) / 427241033973822503162742248598499764951177188104149830285873966335263855003465)
def q11EdgeS001G018082P01LogH3 : Rat := ((2452925192186548226171211406455099605961246110979695 : Rat) / 17167736818636743977026918506673003672218368514000693)
def q11EdgeS001G018082P01LogH4 : Rat := ((54758995805112526920022292 : Rat) / 492748261582066097751000099)
def q11EdgeS001G018082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G018082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G018082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G018082P01LogP1 : Rat := ((1020995851193142335809 : Rat) / 4977255167495617149000001)
def q11EdgeS001G018082P01LogP2 : Rat := ((1042432528153609248064179418799756523684481 : Rat) / 24773069002361823920673764078893223192234298000001)
def q11EdgeS001G018082P01LogP3 : Rat := ((1064319286393613586359626212439122534981887356313237491263880129 : Rat) / 123301885706730881143648556594083626248535985022842663863167089851447000001)
def q11EdgeS001G018082P01LogP4 : Rat := ((1086665575752725337591039116660844446059745128565945172463732909600001818707640239361 : Rat) / 613704947795780253910981580264553314183628578397815826145546808422881065207091113999188468596000001)
def q11EdgeS001G018082P01LogP5 : Rat := ((1109481044477939899167138477989378521762756619145675481477386409775232647992603057524069680715623401578049 : Rat) / 3054566122734175226128744085792377796349926218955164925251059197473057868880881817643076854510835224719594719488085745000001)
def q11EdgeS001G018082P01LogP6 : Rat := ((1132775543389410858543285074667069352121717416056036184745410447237941501556652064731677106129900214262787228135065400481056641 : Rat) / 15203355018835725164914183973237284861024999831465306796919708111849597645024127730726311976016230410823574530479144739383663908254327988702894000001)
theorem q11EdgeS001G018082P01LogH6_exact : hsum (q11EdgeS001G018082P01LogY ^ 2) 6 0 = q11EdgeS001G018082P01LogH6 := by
  have hBridge1 : q11EdgeS001G018082P01LogY = N3.frac (31953025697) (2230976281249) := rfl
  have hInt2 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31953025697 : Int) * (31953025697 : Int) * (4977255167495617149000001 : Int) = (1020995851193142335809 : Int) * 2230976281249 * 2230976281249 := rfl
  have hBridge6 : (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogY) = N3.frac (1020995851193142335809) (4977255167495617149000001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P01LogY ^ 2) = (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogY) := pow_two q11EdgeS001G018082P01LogY
  have hBridge8 : (q11EdgeS001G018082P01LogY ^ 2) = N3.frac (1020995851193142335809) (4977255167495617149000001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G018082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G018082P01LogH5_exact : hsum (q11EdgeS001G018082P01LogY ^ 2) 5 1 = q11EdgeS001G018082P01LogH5 := by
  have hBridge1 : q11EdgeS001G018082P01LogY = N3.frac (31953025697) (2230976281249) := rfl
  have hInt2 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31953025697 : Int) * (31953025697 : Int) * (4977255167495617149000001 : Int) = (1020995851193142335809 : Int) * 2230976281249 * 2230976281249 := rfl
  have hBridge6 : (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogY) = N3.frac (1020995851193142335809) (4977255167495617149000001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P01LogY ^ 2) = (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogY) := pow_two q11EdgeS001G018082P01LogY
  have hBridge8 : (q11EdgeS001G018082P01LogY ^ 2) = N3.frac (1020995851193142335809) (4977255167495617149000001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1020995851193142335809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4977255167495617149000001 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G018082P01LogY ^ 2) * q11EdgeS001G018082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G018082P01LogY ^ 2) * q11EdgeS001G018082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G018082P01LogY ^ 2) * q11EdgeS001G018082P01LogH6)) = q11EdgeS001G018082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P01LogY ^ 2) 5 0 q11EdgeS001G018082P01LogH6 q11EdgeS001G018082P01LogH5 q11EdgeS001G018082P01LogH6_exact hBridge32
theorem q11EdgeS001G018082P01LogH4_exact : hsum (q11EdgeS001G018082P01LogY ^ 2) 4 2 = q11EdgeS001G018082P01LogH4 := by
  have hBridge1 : q11EdgeS001G018082P01LogY = N3.frac (31953025697) (2230976281249) := rfl
  have hInt2 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31953025697 : Int) * (31953025697 : Int) * (4977255167495617149000001 : Int) = (1020995851193142335809 : Int) * 2230976281249 * 2230976281249 := rfl
  have hBridge6 : (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogY) = N3.frac (1020995851193142335809) (4977255167495617149000001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P01LogY ^ 2) = (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogY) := pow_two q11EdgeS001G018082P01LogY
  have hBridge8 : (q11EdgeS001G018082P01LogY ^ 2) = N3.frac (1020995851193142335809) (4977255167495617149000001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P01LogH4 = N3.frac (54758995805112526920022292) (492748261582066097751000099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54749806842451788639000011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1020995851193142335809 : Int) * (1 : Int) * (54749806842451788639000011 : Int) = (1020995851193142335809 : Int) * 4977255167495617149000001 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G018082P01LogY ^ 2) * q11EdgeS001G018082P01LogH5) = N3.frac (1020995851193142335809) (54749806842451788639000011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54749806842451788639000011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (492748261582066097751000099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54749806842451788639000011 + (1020995851193142335809 : Int) * 9) * (492748261582066097751000099 : Int) = (54758995805112526920022292 : Int) * 9 * 54749806842451788639000011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G018082P01LogY ^ 2) * q11EdgeS001G018082P01LogH5)) = N3.frac (54758995805112526920022292) (492748261582066097751000099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (492748261582066097751000099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (492748261582066097751000099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54758995805112526920022292 : Int) * 492748261582066097751000099 = (54758995805112526920022292 : Int) * 492748261582066097751000099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G018082P01LogY ^ 2) * q11EdgeS001G018082P01LogH5)) = q11EdgeS001G018082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P01LogY ^ 2) 4 1 q11EdgeS001G018082P01LogH5 q11EdgeS001G018082P01LogH4 q11EdgeS001G018082P01LogH5_exact hBridge32
theorem q11EdgeS001G018082P01LogH3_exact : hsum (q11EdgeS001G018082P01LogY ^ 2) 3 3 = q11EdgeS001G018082P01LogH3 := by
  have hBridge1 : q11EdgeS001G018082P01LogY = N3.frac (31953025697) (2230976281249) := rfl
  have hInt2 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31953025697 : Int) * (31953025697 : Int) * (4977255167495617149000001 : Int) = (1020995851193142335809 : Int) * 2230976281249 * 2230976281249 := rfl
  have hBridge6 : (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogY) = N3.frac (1020995851193142335809) (4977255167495617149000001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P01LogY ^ 2) = (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogY) := pow_two q11EdgeS001G018082P01LogY
  have hBridge8 : (q11EdgeS001G018082P01LogY ^ 2) = N3.frac (1020995851193142335809) (4977255167495617149000001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P01LogH3 = N3.frac (2452925192186548226171211406455099605961246110979695) (17167736818636743977026918506673003672218368514000693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P01LogH4 = N3.frac (54758995805112526920022292) (492748261582066097751000099) := rfl
  have hInt19 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (492748261582066097751000099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2452533831233820568146702643810429096031195502000099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1020995851193142335809 : Int) * (54758995805112526920022292 : Int) * (2452533831233820568146702643810429096031195502000099 : Int) = (55908707532522574929823234952929990007229854228 : Int) * 4977255167495617149000001 * 492748261582066097751000099 := rfl
  have hBridge23 : ((q11EdgeS001G018082P01LogY ^ 2) * q11EdgeS001G018082P01LogH4) = N3.frac (55908707532522574929823234952929990007229854228) (2452533831233820568146702643810429096031195502000099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2452533831233820568146702643810429096031195502000099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17167736818636743977026918506673003672218368514000693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2452533831233820568146702643810429096031195502000099 + (55908707532522574929823234952929990007229854228 : Int) * 7) * (17167736818636743977026918506673003672218368514000693 : Int) = (2452925192186548226171211406455099605961246110979695 : Int) * 7 * 2452533831233820568146702643810429096031195502000099 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G018082P01LogY ^ 2) * q11EdgeS001G018082P01LogH4)) = N3.frac (2452925192186548226171211406455099605961246110979695) (17167736818636743977026918506673003672218368514000693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17167736818636743977026918506673003672218368514000693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17167736818636743977026918506673003672218368514000693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2452925192186548226171211406455099605961246110979695 : Int) * 17167736818636743977026918506673003672218368514000693 = (2452925192186548226171211406455099605961246110979695 : Int) * 17167736818636743977026918506673003672218368514000693 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G018082P01LogY ^ 2) * q11EdgeS001G018082P01LogH4)) = q11EdgeS001G018082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P01LogY ^ 2) 3 2 q11EdgeS001G018082P01LogH4 q11EdgeS001G018082P01LogH3 q11EdgeS001G018082P01LogH4_exact hBridge32
theorem q11EdgeS001G018082P01LogH2_exact : hsum (q11EdgeS001G018082P01LogY ^ 2) 2 4 = q11EdgeS001G018082P01LogH2 := by
  have hBridge1 : q11EdgeS001G018082P01LogY = N3.frac (31953025697) (2230976281249) := rfl
  have hInt2 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31953025697 : Int) * (31953025697 : Int) * (4977255167495617149000001 : Int) = (1020995851193142335809 : Int) * 2230976281249 * 2230976281249 := rfl
  have hBridge6 : (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogY) = N3.frac (1020995851193142335809) (4977255167495617149000001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P01LogY ^ 2) = (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogY) := pow_two q11EdgeS001G018082P01LogY
  have hBridge8 : (q11EdgeS001G018082P01LogY ^ 2) = N3.frac (1020995851193142335809) (4977255167495617149000001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P01LogH2 = N3.frac (85460728926987048667839029052810484313791797866752342380749055169721122991968) (427241033973822503162742248598499764951177188104149830285873966335263855003465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P01LogH3 = N3.frac (2452925192186548226171211406455099605961246110979695) (17167736818636743977026918506673003672218368514000693) := rfl
  have hInt19 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17167736818636743977026918506673003672218368514000693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85448206794764500632548449719699952990235437620829966057174793267052771000693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1020995851193142335809 : Int) * (2452925192186548226171211406455099605961246110979695 : Int) * (85448206794764500632548449719699952990235437620829966057174793267052771000693 : Int) = (2504426444509607058115866622106264711272049184475264714852380533670398255 : Int) * 4977255167495617149000001 * 17167736818636743977026918506673003672218368514000693 := rfl
  have hBridge23 : ((q11EdgeS001G018082P01LogY ^ 2) * q11EdgeS001G018082P01LogH3) = N3.frac (2504426444509607058115866622106264711272049184475264714852380533670398255) (85448206794764500632548449719699952990235437620829966057174793267052771000693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85448206794764500632548449719699952990235437620829966057174793267052771000693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (427241033973822503162742248598499764951177188104149830285873966335263855003465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 85448206794764500632548449719699952990235437620829966057174793267052771000693 + (2504426444509607058115866622106264711272049184475264714852380533670398255 : Int) * 5) * (427241033973822503162742248598499764951177188104149830285873966335263855003465 : Int) = (85460728926987048667839029052810484313791797866752342380749055169721122991968 : Int) * 5 * 85448206794764500632548449719699952990235437620829966057174793267052771000693 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G018082P01LogY ^ 2) * q11EdgeS001G018082P01LogH3)) = N3.frac (85460728926987048667839029052810484313791797866752342380749055169721122991968) (427241033973822503162742248598499764951177188104149830285873966335263855003465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (427241033973822503162742248598499764951177188104149830285873966335263855003465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (427241033973822503162742248598499764951177188104149830285873966335263855003465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85460728926987048667839029052810484313791797866752342380749055169721122991968 : Int) * 427241033973822503162742248598499764951177188104149830285873966335263855003465 = (85460728926987048667839029052810484313791797866752342380749055169721122991968 : Int) * 427241033973822503162742248598499764951177188104149830285873966335263855003465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G018082P01LogY ^ 2) * q11EdgeS001G018082P01LogH3)) = q11EdgeS001G018082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P01LogY ^ 2) 2 3 q11EdgeS001G018082P01LogH3 q11EdgeS001G018082P01LogH2 q11EdgeS001G018082P01LogH3_exact hBridge32
theorem q11EdgeS001G018082P01LogH1_exact : hsum (q11EdgeS001G018082P01LogY ^ 2) 1 5 = q11EdgeS001G018082P01LogH1 := by
  have hBridge1 : q11EdgeS001G018082P01LogY = N3.frac (31953025697) (2230976281249) := rfl
  have hInt2 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31953025697 : Int) * (31953025697 : Int) * (4977255167495617149000001 : Int) = (1020995851193142335809 : Int) * 2230976281249 * 2230976281249 := rfl
  have hBridge6 : (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogY) = N3.frac (1020995851193142335809) (4977255167495617149000001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P01LogY ^ 2) = (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogY) := pow_two q11EdgeS001G018082P01LogY
  have hBridge8 : (q11EdgeS001G018082P01LogY ^ 2) = N3.frac (1020995851193142335809) (4977255167495617149000001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P01LogH1 = N3.frac (708916469753800588810609221984154263438312364486933634292875530106776425658142646448013244502645783267) (2126487644112378579801551175616677233646273024148431837594319691185282890942570710007188043685140003465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P01LogH2 = N3.frac (85460728926987048667839029052810484313791797866752342380749055169721122991968) (427241033973822503162742248598499764951177188104149830285873966335263855003465) := rfl
  have hInt19 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (427241033973822503162742248598499764951177188104149830285873966335263855003465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2126487644112378579801551175616677233646273024148431837594319691185282890942570710007188043685140003465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1020995851193142335809 : Int) * (85460728926987048667839029052810484313791797866752342380749055169721122991968 : Int) * (2126487644112378579801551175616677233646273024148431837594319691185282890942570710007188043685140003465 : Int) = (87255049674395543425496778595185556221356437456355094768966378348795343952409778950563274265782112 : Int) * 4977255167495617149000001 * 427241033973822503162742248598499764951177188104149830285873966335263855003465 := rfl
  have hBridge23 : ((q11EdgeS001G018082P01LogY ^ 2) * q11EdgeS001G018082P01LogH2) = N3.frac (87255049674395543425496778595185556221356437456355094768966378348795343952409778950563274265782112) (2126487644112378579801551175616677233646273024148431837594319691185282890942570710007188043685140003465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2126487644112378579801551175616677233646273024148431837594319691185282890942570710007188043685140003465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2126487644112378579801551175616677233646273024148431837594319691185282890942570710007188043685140003465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2126487644112378579801551175616677233646273024148431837594319691185282890942570710007188043685140003465 + (87255049674395543425496778595185556221356437456355094768966378348795343952409778950563274265782112 : Int) * 3) * (2126487644112378579801551175616677233646273024148431837594319691185282890942570710007188043685140003465 : Int) = (708916469753800588810609221984154263438312364486933634292875530106776425658142646448013244502645783267 : Int) * 3 * 2126487644112378579801551175616677233646273024148431837594319691185282890942570710007188043685140003465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G018082P01LogY ^ 2) * q11EdgeS001G018082P01LogH2)) = N3.frac (708916469753800588810609221984154263438312364486933634292875530106776425658142646448013244502645783267) (2126487644112378579801551175616677233646273024148431837594319691185282890942570710007188043685140003465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2126487644112378579801551175616677233646273024148431837594319691185282890942570710007188043685140003465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2126487644112378579801551175616677233646273024148431837594319691185282890942570710007188043685140003465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (708916469753800588810609221984154263438312364486933634292875530106776425658142646448013244502645783267 : Int) * 2126487644112378579801551175616677233646273024148431837594319691185282890942570710007188043685140003465 = (708916469753800588810609221984154263438312364486933634292875530106776425658142646448013244502645783267 : Int) * 2126487644112378579801551175616677233646273024148431837594319691185282890942570710007188043685140003465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G018082P01LogY ^ 2) * q11EdgeS001G018082P01LogH2)) = q11EdgeS001G018082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P01LogY ^ 2) 1 4 q11EdgeS001G018082P01LogH2 q11EdgeS001G018082P01LogH1 q11EdgeS001G018082P01LogH2_exact hBridge32
theorem q11EdgeS001G018082P01LogH0_exact : hsum (q11EdgeS001G018082P01LogY ^ 2) 0 6 = q11EdgeS001G018082P01LogH0 := by
  have hBridge1 : q11EdgeS001G018082P01LogY = N3.frac (31953025697) (2230976281249) := rfl
  have hInt2 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31953025697 : Int) * (31953025697 : Int) * (4977255167495617149000001 : Int) = (1020995851193142335809 : Int) * 2230976281249 * 2230976281249 := rfl
  have hBridge6 : (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogY) = N3.frac (1020995851193142335809) (4977255167495617149000001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P01LogY ^ 2) = (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogY) := pow_two q11EdgeS001G018082P01LogY
  have hBridge8 : (q11EdgeS001G018082P01LogY ^ 2) = N3.frac (1020995851193142335809) (4977255167495617149000001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P01LogH0 = N3.frac (10584795416048378277711616965655895304457463162346255486556903468621231251353729193621681832000729789691764564886494839172111468) (10584071615273917158536098257270589064352494348679646465994920119244145515672255498133261300880044053653395703026217106425003465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P01LogH1 = N3.frac (708916469753800588810609221984154263438312364486933634292875530106776425658142646448013244502645783267) (2126487644112378579801551175616677233646273024148431837594319691185282890942570710007188043685140003465) := rfl
  have hInt19 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2126487644112378579801551175616677233646273024148431837594319691185282890942570710007188043685140003465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10584071615273917158536098257270589064352494348679646465994920119244145515672255498133261300880044053653395703026217106425003465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1020995851193142335809 : Int) * (708916469753800588810609221984154263438312364486933634292875530106776425658142646448013244502645783267 : Int) * (10584071615273917158536098257270589064352494348679646465994920119244145515672255498133261300880044053653395703026217106425003465 : Int) = (723800774461119175518708385306240104968813666609020561983349377085735681473695488420531120685736038368861860277732747108003 : Int) * 4977255167495617149000001 * 2126487644112378579801551175616677233646273024148431837594319691185282890942570710007188043685140003465 := rfl
  have hBridge23 : ((q11EdgeS001G018082P01LogY ^ 2) * q11EdgeS001G018082P01LogH1) = N3.frac (723800774461119175518708385306240104968813666609020561983349377085735681473695488420531120685736038368861860277732747108003) (10584071615273917158536098257270589064352494348679646465994920119244145515672255498133261300880044053653395703026217106425003465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10584071615273917158536098257270589064352494348679646465994920119244145515672255498133261300880044053653395703026217106425003465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10584071615273917158536098257270589064352494348679646465994920119244145515672255498133261300880044053653395703026217106425003465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10584071615273917158536098257270589064352494348679646465994920119244145515672255498133261300880044053653395703026217106425003465 + (723800774461119175518708385306240104968813666609020561983349377085735681473695488420531120685736038368861860277732747108003 : Int) * 1) * (10584071615273917158536098257270589064352494348679646465994920119244145515672255498133261300880044053653395703026217106425003465 : Int) = (10584795416048378277711616965655895304457463162346255486556903468621231251353729193621681832000729789691764564886494839172111468 : Int) * 1 * 10584071615273917158536098257270589064352494348679646465994920119244145515672255498133261300880044053653395703026217106425003465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G018082P01LogY ^ 2) * q11EdgeS001G018082P01LogH1)) = N3.frac (10584795416048378277711616965655895304457463162346255486556903468621231251353729193621681832000729789691764564886494839172111468) (10584071615273917158536098257270589064352494348679646465994920119244145515672255498133261300880044053653395703026217106425003465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10584071615273917158536098257270589064352494348679646465994920119244145515672255498133261300880044053653395703026217106425003465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10584071615273917158536098257270589064352494348679646465994920119244145515672255498133261300880044053653395703026217106425003465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10584795416048378277711616965655895304457463162346255486556903468621231251353729193621681832000729789691764564886494839172111468 : Int) * 10584071615273917158536098257270589064352494348679646465994920119244145515672255498133261300880044053653395703026217106425003465 = (10584795416048378277711616965655895304457463162346255486556903468621231251353729193621681832000729789691764564886494839172111468 : Int) * 10584071615273917158536098257270589064352494348679646465994920119244145515672255498133261300880044053653395703026217106425003465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G018082P01LogY ^ 2) * q11EdgeS001G018082P01LogH1)) = q11EdgeS001G018082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P01LogY ^ 2) 0 5 q11EdgeS001G018082P01LogH1 q11EdgeS001G018082P01LogH0 q11EdgeS001G018082P01LogH1_exact hBridge32
theorem q11EdgeS001G018082P01LogP0_exact : (q11EdgeS001G018082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G018082P01LogP0 := by
  have hBridge1 : q11EdgeS001G018082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G018082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G018082P01LogP1_exact : (q11EdgeS001G018082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G018082P01LogP1 := by
  have hBridge1 : q11EdgeS001G018082P01LogP1 = N3.frac (1020995851193142335809) (4977255167495617149000001) := rfl
  have hBridge2 : q11EdgeS001G018082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G018082P01LogY = N3.frac (31953025697) (2230976281249) := rfl
  have hInt4 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31953025697 : Int) * (31953025697 : Int) * (4977255167495617149000001 : Int) = (1020995851193142335809 : Int) * 2230976281249 * 2230976281249 := rfl
  have hBridge8 : (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogY) = N3.frac (1020995851193142335809) (4977255167495617149000001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P01LogY ^ 2) = (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogY) := pow_two q11EdgeS001G018082P01LogY
  have hBridge10 : (q11EdgeS001G018082P01LogY ^ 2) = N3.frac (1020995851193142335809) (4977255167495617149000001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1020995851193142335809 : Int) * (4977255167495617149000001 : Int) = (1020995851193142335809 : Int) * 1 * 4977255167495617149000001 := rfl
  have hBridge15 : (q11EdgeS001G018082P01LogP0 * (q11EdgeS001G018082P01LogY ^ 2)) = N3.frac (1020995851193142335809) (4977255167495617149000001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1020995851193142335809 : Int) * 4977255167495617149000001 = (1020995851193142335809 : Int) * 4977255167495617149000001 := rfl
  have hBridge19 : (q11EdgeS001G018082P01LogP0 * (q11EdgeS001G018082P01LogY ^ 2)) = q11EdgeS001G018082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P01LogY ^ 2) 0 q11EdgeS001G018082P01LogP0 q11EdgeS001G018082P01LogP1 q11EdgeS001G018082P01LogP0_exact hBridge19
theorem q11EdgeS001G018082P01LogP2_exact : (q11EdgeS001G018082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G018082P01LogP2 := by
  have hBridge1 : q11EdgeS001G018082P01LogP2 = N3.frac (1042432528153609248064179418799756523684481) (24773069002361823920673764078893223192234298000001) := rfl
  have hBridge2 : q11EdgeS001G018082P01LogP1 = N3.frac (1020995851193142335809) (4977255167495617149000001) := rfl
  have hBridge3 : q11EdgeS001G018082P01LogY = N3.frac (31953025697) (2230976281249) := rfl
  have hInt4 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31953025697 : Int) * (31953025697 : Int) * (4977255167495617149000001 : Int) = (1020995851193142335809 : Int) * 2230976281249 * 2230976281249 := rfl
  have hBridge8 : (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogY) = N3.frac (1020995851193142335809) (4977255167495617149000001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P01LogY ^ 2) = (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogY) := pow_two q11EdgeS001G018082P01LogY
  have hBridge10 : (q11EdgeS001G018082P01LogY ^ 2) = N3.frac (1020995851193142335809) (4977255167495617149000001) := hBridge9.trans hBridge8
  have hInt11 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24773069002361823920673764078893223192234298000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1020995851193142335809 : Int) * (1020995851193142335809 : Int) * (24773069002361823920673764078893223192234298000001 : Int) = (1042432528153609248064179418799756523684481 : Int) * 4977255167495617149000001 * 4977255167495617149000001 := rfl
  have hBridge15 : (q11EdgeS001G018082P01LogP1 * (q11EdgeS001G018082P01LogY ^ 2)) = N3.frac (1042432528153609248064179418799756523684481) (24773069002361823920673764078893223192234298000001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24773069002361823920673764078893223192234298000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24773069002361823920673764078893223192234298000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1042432528153609248064179418799756523684481 : Int) * 24773069002361823920673764078893223192234298000001 = (1042432528153609248064179418799756523684481 : Int) * 24773069002361823920673764078893223192234298000001 := rfl
  have hBridge19 : (q11EdgeS001G018082P01LogP1 * (q11EdgeS001G018082P01LogY ^ 2)) = q11EdgeS001G018082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P01LogY ^ 2) 1 q11EdgeS001G018082P01LogP1 q11EdgeS001G018082P01LogP2 q11EdgeS001G018082P01LogP1_exact hBridge19
theorem q11EdgeS001G018082P01LogP3_exact : (q11EdgeS001G018082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G018082P01LogP3 := by
  have hBridge1 : q11EdgeS001G018082P01LogP3 = N3.frac (1064319286393613586359626212439122534981887356313237491263880129) (123301885706730881143648556594083626248535985022842663863167089851447000001) := rfl
  have hBridge2 : q11EdgeS001G018082P01LogP2 = N3.frac (1042432528153609248064179418799756523684481) (24773069002361823920673764078893223192234298000001) := rfl
  have hBridge3 : q11EdgeS001G018082P01LogY = N3.frac (31953025697) (2230976281249) := rfl
  have hInt4 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31953025697 : Int) * (31953025697 : Int) * (4977255167495617149000001 : Int) = (1020995851193142335809 : Int) * 2230976281249 * 2230976281249 := rfl
  have hBridge8 : (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogY) = N3.frac (1020995851193142335809) (4977255167495617149000001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P01LogY ^ 2) = (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogY) := pow_two q11EdgeS001G018082P01LogY
  have hBridge10 : (q11EdgeS001G018082P01LogY ^ 2) = N3.frac (1020995851193142335809) (4977255167495617149000001) := hBridge9.trans hBridge8
  have hInt11 : (24773069002361823920673764078893223192234298000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123301885706730881143648556594083626248535985022842663863167089851447000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1042432528153609248064179418799756523684481 : Int) * (1020995851193142335809 : Int) * (123301885706730881143648556594083626248535985022842663863167089851447000001 : Int) = (1064319286393613586359626212439122534981887356313237491263880129 : Int) * 24773069002361823920673764078893223192234298000001 * 4977255167495617149000001 := rfl
  have hBridge15 : (q11EdgeS001G018082P01LogP2 * (q11EdgeS001G018082P01LogY ^ 2)) = N3.frac (1064319286393613586359626212439122534981887356313237491263880129) (123301885706730881143648556594083626248535985022842663863167089851447000001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (123301885706730881143648556594083626248535985022842663863167089851447000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (123301885706730881143648556594083626248535985022842663863167089851447000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1064319286393613586359626212439122534981887356313237491263880129 : Int) * 123301885706730881143648556594083626248535985022842663863167089851447000001 = (1064319286393613586359626212439122534981887356313237491263880129 : Int) * 123301885706730881143648556594083626248535985022842663863167089851447000001 := rfl
  have hBridge19 : (q11EdgeS001G018082P01LogP2 * (q11EdgeS001G018082P01LogY ^ 2)) = q11EdgeS001G018082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P01LogY ^ 2) 2 q11EdgeS001G018082P01LogP2 q11EdgeS001G018082P01LogP3 q11EdgeS001G018082P01LogP2_exact hBridge19
theorem q11EdgeS001G018082P01LogP4_exact : (q11EdgeS001G018082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G018082P01LogP4 := by
  have hBridge1 : q11EdgeS001G018082P01LogP4 = N3.frac (1086665575752725337591039116660844446059745128565945172463732909600001818707640239361) (613704947795780253910981580264553314183628578397815826145546808422881065207091113999188468596000001) := rfl
  have hBridge2 : q11EdgeS001G018082P01LogP3 = N3.frac (1064319286393613586359626212439122534981887356313237491263880129) (123301885706730881143648556594083626248535985022842663863167089851447000001) := rfl
  have hBridge3 : q11EdgeS001G018082P01LogY = N3.frac (31953025697) (2230976281249) := rfl
  have hInt4 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31953025697 : Int) * (31953025697 : Int) * (4977255167495617149000001 : Int) = (1020995851193142335809 : Int) * 2230976281249 * 2230976281249 := rfl
  have hBridge8 : (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogY) = N3.frac (1020995851193142335809) (4977255167495617149000001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P01LogY ^ 2) = (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogY) := pow_two q11EdgeS001G018082P01LogY
  have hBridge10 : (q11EdgeS001G018082P01LogY ^ 2) = N3.frac (1020995851193142335809) (4977255167495617149000001) := hBridge9.trans hBridge8
  have hInt11 : (123301885706730881143648556594083626248535985022842663863167089851447000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (613704947795780253910981580264553314183628578397815826145546808422881065207091113999188468596000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1064319286393613586359626212439122534981887356313237491263880129 : Int) * (1020995851193142335809 : Int) * (613704947795780253910981580264553314183628578397815826145546808422881065207091113999188468596000001 : Int) = (1086665575752725337591039116660844446059745128565945172463732909600001818707640239361 : Int) * 123301885706730881143648556594083626248535985022842663863167089851447000001 * 4977255167495617149000001 := rfl
  have hBridge15 : (q11EdgeS001G018082P01LogP3 * (q11EdgeS001G018082P01LogY ^ 2)) = N3.frac (1086665575752725337591039116660844446059745128565945172463732909600001818707640239361) (613704947795780253910981580264553314183628578397815826145546808422881065207091113999188468596000001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (613704947795780253910981580264553314183628578397815826145546808422881065207091113999188468596000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (613704947795780253910981580264553314183628578397815826145546808422881065207091113999188468596000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1086665575752725337591039116660844446059745128565945172463732909600001818707640239361 : Int) * 613704947795780253910981580264553314183628578397815826145546808422881065207091113999188468596000001 = (1086665575752725337591039116660844446059745128565945172463732909600001818707640239361 : Int) * 613704947795780253910981580264553314183628578397815826145546808422881065207091113999188468596000001 := rfl
  have hBridge19 : (q11EdgeS001G018082P01LogP3 * (q11EdgeS001G018082P01LogY ^ 2)) = q11EdgeS001G018082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P01LogY ^ 2) 3 q11EdgeS001G018082P01LogP3 q11EdgeS001G018082P01LogP4 q11EdgeS001G018082P01LogP3_exact hBridge19
theorem q11EdgeS001G018082P01LogP5_exact : (q11EdgeS001G018082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G018082P01LogP5 := by
  have hBridge1 : q11EdgeS001G018082P01LogP5 = N3.frac (1109481044477939899167138477989378521762756619145675481477386409775232647992603057524069680715623401578049) (3054566122734175226128744085792377796349926218955164925251059197473057868880881817643076854510835224719594719488085745000001) := rfl
  have hBridge2 : q11EdgeS001G018082P01LogP4 = N3.frac (1086665575752725337591039116660844446059745128565945172463732909600001818707640239361) (613704947795780253910981580264553314183628578397815826145546808422881065207091113999188468596000001) := rfl
  have hBridge3 : q11EdgeS001G018082P01LogY = N3.frac (31953025697) (2230976281249) := rfl
  have hInt4 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31953025697 : Int) * (31953025697 : Int) * (4977255167495617149000001 : Int) = (1020995851193142335809 : Int) * 2230976281249 * 2230976281249 := rfl
  have hBridge8 : (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogY) = N3.frac (1020995851193142335809) (4977255167495617149000001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P01LogY ^ 2) = (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogY) := pow_two q11EdgeS001G018082P01LogY
  have hBridge10 : (q11EdgeS001G018082P01LogY ^ 2) = N3.frac (1020995851193142335809) (4977255167495617149000001) := hBridge9.trans hBridge8
  have hInt11 : (613704947795780253910981580264553314183628578397815826145546808422881065207091113999188468596000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3054566122734175226128744085792377796349926218955164925251059197473057868880881817643076854510835224719594719488085745000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1086665575752725337591039116660844446059745128565945172463732909600001818707640239361 : Int) * (1020995851193142335809 : Int) * (3054566122734175226128744085792377796349926218955164925251059197473057868880881817643076854510835224719594719488085745000001 : Int) = (1109481044477939899167138477989378521762756619145675481477386409775232647992603057524069680715623401578049 : Int) * 613704947795780253910981580264553314183628578397815826145546808422881065207091113999188468596000001 * 4977255167495617149000001 := rfl
  have hBridge15 : (q11EdgeS001G018082P01LogP4 * (q11EdgeS001G018082P01LogY ^ 2)) = N3.frac (1109481044477939899167138477989378521762756619145675481477386409775232647992603057524069680715623401578049) (3054566122734175226128744085792377796349926218955164925251059197473057868880881817643076854510835224719594719488085745000001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3054566122734175226128744085792377796349926218955164925251059197473057868880881817643076854510835224719594719488085745000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3054566122734175226128744085792377796349926218955164925251059197473057868880881817643076854510835224719594719488085745000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1109481044477939899167138477989378521762756619145675481477386409775232647992603057524069680715623401578049 : Int) * 3054566122734175226128744085792377796349926218955164925251059197473057868880881817643076854510835224719594719488085745000001 = (1109481044477939899167138477989378521762756619145675481477386409775232647992603057524069680715623401578049 : Int) * 3054566122734175226128744085792377796349926218955164925251059197473057868880881817643076854510835224719594719488085745000001 := rfl
  have hBridge19 : (q11EdgeS001G018082P01LogP4 * (q11EdgeS001G018082P01LogY ^ 2)) = q11EdgeS001G018082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P01LogY ^ 2) 4 q11EdgeS001G018082P01LogP4 q11EdgeS001G018082P01LogP5 q11EdgeS001G018082P01LogP4_exact hBridge19
theorem q11EdgeS001G018082P01LogP6_exact : (q11EdgeS001G018082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G018082P01LogP6 := by
  have hBridge1 : q11EdgeS001G018082P01LogP6 = N3.frac (1132775543389410858543285074667069352121717416056036184745410447237941501556652064731677106129900214262787228135065400481056641) (15203355018835725164914183973237284861024999831465306796919708111849597645024127730726311976016230410823574530479144739383663908254327988702894000001) := rfl
  have hBridge2 : q11EdgeS001G018082P01LogP5 = N3.frac (1109481044477939899167138477989378521762756619145675481477386409775232647992603057524069680715623401578049) (3054566122734175226128744085792377796349926218955164925251059197473057868880881817643076854510835224719594719488085745000001) := rfl
  have hBridge3 : q11EdgeS001G018082P01LogY = N3.frac (31953025697) (2230976281249) := rfl
  have hInt4 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31953025697 : Int) * (31953025697 : Int) * (4977255167495617149000001 : Int) = (1020995851193142335809 : Int) * 2230976281249 * 2230976281249 := rfl
  have hBridge8 : (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogY) = N3.frac (1020995851193142335809) (4977255167495617149000001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P01LogY ^ 2) = (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogY) := pow_two q11EdgeS001G018082P01LogY
  have hBridge10 : (q11EdgeS001G018082P01LogY ^ 2) = N3.frac (1020995851193142335809) (4977255167495617149000001) := hBridge9.trans hBridge8
  have hInt11 : (3054566122734175226128744085792377796349926218955164925251059197473057868880881817643076854510835224719594719488085745000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15203355018835725164914183973237284861024999831465306796919708111849597645024127730726311976016230410823574530479144739383663908254327988702894000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1109481044477939899167138477989378521762756619145675481477386409775232647992603057524069680715623401578049 : Int) * (1020995851193142335809 : Int) * (15203355018835725164914183973237284861024999831465306796919708111849597645024127730726311976016230410823574530479144739383663908254327988702894000001 : Int) = (1132775543389410858543285074667069352121717416056036184745410447237941501556652064731677106129900214262787228135065400481056641 : Int) * 3054566122734175226128744085792377796349926218955164925251059197473057868880881817643076854510835224719594719488085745000001 * 4977255167495617149000001 := rfl
  have hBridge15 : (q11EdgeS001G018082P01LogP5 * (q11EdgeS001G018082P01LogY ^ 2)) = N3.frac (1132775543389410858543285074667069352121717416056036184745410447237941501556652064731677106129900214262787228135065400481056641) (15203355018835725164914183973237284861024999831465306796919708111849597645024127730726311976016230410823574530479144739383663908254327988702894000001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15203355018835725164914183973237284861024999831465306796919708111849597645024127730726311976016230410823574530479144739383663908254327988702894000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15203355018835725164914183973237284861024999831465306796919708111849597645024127730726311976016230410823574530479144739383663908254327988702894000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1132775543389410858543285074667069352121717416056036184745410447237941501556652064731677106129900214262787228135065400481056641 : Int) * 15203355018835725164914183973237284861024999831465306796919708111849597645024127730726311976016230410823574530479144739383663908254327988702894000001 = (1132775543389410858543285074667069352121717416056036184745410447237941501556652064731677106129900214262787228135065400481056641 : Int) * 15203355018835725164914183973237284861024999831465306796919708111849597645024127730726311976016230410823574530479144739383663908254327988702894000001 := rfl
  have hBridge19 : (q11EdgeS001G018082P01LogP5 * (q11EdgeS001G018082P01LogY ^ 2)) = q11EdgeS001G018082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P01LogY ^ 2) 5 q11EdgeS001G018082P01LogP5 q11EdgeS001G018082P01LogP6 q11EdgeS001G018082P01LogP5_exact hBridge19
def q11EdgeS001G018082P01LogPositive : QI := ⟨((388936075947 : Rat) / 274877906944), ((777872151895 : Rat) / 549755813888)⟩
theorem q11EdgeS001G018082P01LogPositive_exact : logPos q11EdgeS001G018082P01LogArgument q11EdgeS001G018082P01LogK = q11EdgeS001G018082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G018082P01LogArgument q11EdgeS001G018082P01LogK q11EdgeS001G018082P01LogDown q11EdgeS001G018082P01LogUp q11EdgeS001G018082P01LogY q11EdgeS001G018082P01LogH0 q11EdgeS001G018082P01LogP6 q11EdgeS001G018082P01LogPositive
    q11EdgeS001G018082P01LogDown_exact q11EdgeS001G018082P01LogUp_exact q11EdgeS001G018082P01LogY_exact q11EdgeS001G018082P01LogH0_exact q11EdgeS001G018082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P01LogDown = N3.frac (1131464653473) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G018082P01LogUp = N3.frac (565732326737) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G018082P01LogY = N3.frac (31953025697) (2230976281249) := rfl
  have hBridge7 : q11EdgeS001G018082P01LogH0 = N3.frac (10584795416048378277711616965655895304457463162346255486556903468621231251353729193621681832000729789691764564886494839172111468) (10584071615273917158536098257270589064352494348679646465994920119244145515672255498133261300880044053653395703026217106425003465) := rfl
  have hBridge8 : q11EdgeS001G018082P01LogP6 = N3.frac (1132775543389410858543285074667069352121717416056036184745410447237941501556652064731677106129900214262787228135065400481056641) (15203355018835725164914183973237284861024999831465306796919708111849597645024127730726311976016230410823574530479144739383663908254327988702894000001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1131464653473 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1131464653472 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G018082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2230976281249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2230976281248 rfl
  have hInt15 : (0 : Int) * 2230976281249 ≤ (31953025697 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31953025697 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G018082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10584071615273917158536098257270589064352494348679646465994920119244145515672255498133261300880044053653395703026217106425003465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23612812732716900330856157266731608467528774192114606025921371822556115403269108019509537358473764773854948177918505815644163495257639527785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31953025697 : Int) * (10584795416048378277711616965655895304457463162346255486556903468621231251353729193621681832000729789691764564886494839172111468 : Int) * (23612812732716900330856157266731608467528774192114606025921371822556115403269108019509537358473764773854948177918505815644163495257639527785 : Int) = (338216239926481637302895899259023989122870959069880784373679974585602635334285174960572688074277355892774358851092193484324359942752393196 : Int) * 2230976281249 * 10584071615273917158536098257270589064352494348679646465994920119244145515672255498133261300880044053653395703026217106425003465 := rfl
  have hBridge21 : (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogH0) = N3.frac (338216239926481637302895899259023989122870959069880784373679974585602635334285174960572688074277355892774358851092193484324359942752393196) (23612812732716900330856157266731608467528774192114606025921371822556115403269108019509537358473764773854948177918505815644163495257639527785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (23612812732716900330856157266731608467528774192114606025921371822556115403269108019509537358473764773854948177918505815644163495257639527785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23612812732716900330856157266731608467528774192114606025921371822556115403269108019509537358473764773854948177918505815644163495257639527785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (338216239926481637302895899259023989122870959069880784373679974585602635334285174960572688074277355892774358851092193484324359942752393196 : Int) * (23612812732716900330856157266731608467528774192114606025921371822556115403269108019509537358473764773854948177918505815644163495257639527785 : Int) = (676432479852963274605791798518047978245741918139761568747359949171205270668570349921145376148554711785548717702184386968648719885504786392 : Int) * 1 * 23612812732716900330856157266731608467528774192114606025921371822556115403269108019509537358473764773854948177918505815644163495257639527785 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogH0)) = N3.frac (676432479852963274605791798518047978245741918139761568747359949171205270668570349921145376148554711785548717702184386968648719885504786392) (23612812732716900330856157266731608467528774192114606025921371822556115403269108019509537358473764773854948177918505815644163495257639527785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15203355018835725164914183973237284861024999831465306796919708111849597645024127730726311976016230410823574530479144739383663908254327988702894000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33918324442430446478048453410826353119123239902423321896350814051412754705292836453575764726049302599606321825429753536820187778297698171545920139246465582281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31953025697 : Int) * (1132775543389410858543285074667069352121717416056036184745410447237941501556652064731677106129900214262787228135065400481056641 : Int) * (33918324442430446478048453410826353119123239902423321896350814051412754705292836453575764726049302599606321825429753536820187778297698171545920139246465582281249 : Int) = (36195606046854983640724419977633430728026378067010964603131939423406207472622468925659385982075297766384646211443146128346799011585503777 : Int) * 2230976281249 * 15203355018835725164914183973237284861024999831465306796919708111849597645024127730726311976016230410823574530479144739383663908254327988702894000001 := rfl
  have hBridge31 : (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogP6) = N3.frac (36195606046854983640724419977633430728026378067010964603131939423406207472622468925659385982075297766384646211443146128346799011585503777) (33918324442430446478048453410826353119123239902423321896350814051412754705292836453575764726049302599606321825429753536820187778297698171545920139246465582281249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2230976281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (31953025697 : Int) * (31953025697 : Int) * (4977255167495617149000001 : Int) = (1020995851193142335809 : Int) * 2230976281249 * 2230976281249 := rfl
  have hBridge36 : (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogY) = N3.frac (1020995851193142335809) (4977255167495617149000001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G018082P01LogY ^ 2) = (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogY) := pow_two q11EdgeS001G018082P01LogY
  have hBridge38 : (q11EdgeS001G018082P01LogY ^ 2) = N3.frac (1020995851193142335809) (4977255167495617149000001) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4977255167495617149000001 - (1020995851193142335809 : Int) * 1) * (4977255167495617149000001 : Int) = (4976234171644424006664192 : Int) * 1 * 4977255167495617149000001 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G018082P01LogY ^ 2)) = N3.frac (4976234171644424006664192) (4977255167495617149000001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (33918324442430446478048453410826353119123239902423321896350814051412754705292836453575764726049302599606321825429753536820187778297698171545920139246465582281249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4977255167495617149000001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33911366698177891049187962183590633559034584855214151610623152045352168747833501090018375166391169491521350851099842087585461114358331830245667892662718649335808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4976234171644424006664192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (36195606046854983640724419977633430728026378067010964603131939423406207472622468925659385982075297766384646211443146128346799011585503777 : Int) * 4977255167495617149000001 * (33911366698177891049187962183590633559034584855214151610623152045352168747833501090018375166391169491521350851099842087585461114358331830245667892662718649335808 : Int) = (36195606046854983640724419977633430728026378067010964603131939423406207472622468925659385982075297766384646211443146128346799011585503777 : Int) * 33918324442430446478048453410826353119123239902423321896350814051412754705292836453575764726049302599606321825429753536820187778297698171545920139246465582281249 * (4976234171644424006664192 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogP6) / ((1 : Rat) - (q11EdgeS001G018082P01LogY ^ 2))) = N3.frac (36195606046854983640724419977633430728026378067010964603131939423406207472622468925659385982075297766384646211443146128346799011585503777) (33911366698177891049187962183590633559034584855214151610623152045352168747833501090018375166391169491521350851099842087585461114358331830245667892662718649335808) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (33911366698177891049187962183590633559034584855214151610623152045352168747833501090018375166391169491521350851099842087585461114358331830245667892662718649335808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16955683349088945524593981091795316779517292427607075805311576022676084373916750545009187583195584745760675425549921043792730557179165915122833946331359324667904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (36195606046854983640724419977633430728026378067010964603131939423406207472622468925659385982075297766384646211443146128346799011585503777 : Int) * (16955683349088945524593981091795316779517292427607075805311576022676084373916750545009187583195584745760675425549921043792730557179165915122833946331359324667904 : Int) = (36195606046854983640724419977633430728026378067010964603131939423406207472622468925659385982075297766384646211443146128346799011585503777 : Int) * 1 * 33911366698177891049187962183590633559034584855214151610623152045352168747833501090018375166391169491521350851099842087585461114358331830245667892662718649335808 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogP6) / ((1 : Rat) - (q11EdgeS001G018082P01LogY ^ 2)))) = N3.frac (36195606046854983640724419977633430728026378067010964603131939423406207472622468925659385982075297766384646211443146128346799011585503777) (16955683349088945524593981091795316779517292427607075805311576022676084373916750545009187583195584745760675425549921043792730557179165915122833946331359324667904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G018082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G018082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G018082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G018082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((565732326737 : Int) * 1099511627776 - (1131464653473 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G018082P01LogUp - q11EdgeS001G018082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1131464653473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1131464653473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1131464653473 : Int) = (1 : Int) * 1099511627776 * (1131464653473 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G018082P01LogUp - q11EdgeS001G018082P01LogDown) / q11EdgeS001G018082P01LogDown) = N3.frac (1) (1131464653473) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (23612812732716900330856157266731608467528774192114606025921371822556115403269108019509537358473764773854948177918505815644163495257639527785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16955683349088945524593981091795316779517292427607075805311576022676084373916750545009187583195584745760675425549921043792730557179165915122833946331359324667904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (254335250236334182868909716376929751692759386414106137079673640340141265608751258175137813747933771186410131383248815656890958357687488726842509194970389870018560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((676432479852963274605791798518047978245741918139761568747359949171205270668570349921145376148554711785548717702184386968648719885504786392 : Int) * 16955683349088945524593981091795316779517292427607075805311576022676084373916750545009187583195584745760675425549921043792730557179165915122833946331359324667904 - (36195606046854983640724419977633430728026378067010964603131939423406207472622468925659385982075297766384646211443146128346799011585503777 : Int) * 23612812732716900330856157266731608467528774192114606025921371822556115403269108019509537358473764773854948177918505815644163495257639527785) * (254335250236334182868909716376929751692759386414106137079673640340141265608751258175137813747933771186410131383248815656890958357687488726842509194970389870018560 : Int) = (7285901344273797038107767949779209111292663973476931719945839948945179713008344299539615033671442468834422081436940118317376128788854721753520225220670636134417 : Int) * 23612812732716900330856157266731608467528774192114606025921371822556115403269108019509537358473764773854948177918505815644163495257639527785 * 16955683349088945524593981091795316779517292427607075805311576022676084373916750545009187583195584745760675425549921043792730557179165915122833946331359324667904 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogP6) / ((1 : Rat) - (q11EdgeS001G018082P01LogY ^ 2))))) = N3.frac (7285901344273797038107767949779209111292663973476931719945839948945179713008344299539615033671442468834422081436940118317376128788854721753520225220670636134417) (254335250236334182868909716376929751692759386414106137079673640340141265608751258175137813747933771186410131383248815656890958357687488726842509194970389870018560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G018082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (254335250236334182868909716376929751692759386414106137079673640340141265608751258175137813747933771186410131383248815656890958357687488726842509194970389870018560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (24255299590714853560343715322201705140376986161623586376159061464323164521098256890786916136544587248459828508686906400384040675896405098613978309151686656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((7285901344273797038107767949779209111292663973476931719945839948945179713008344299539615033671442468834422081436940118317376128788854721753520225220670636134417 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 254335250236334182868909716376929751692759386414106137079673640340141265608751258175137813747933771186410131383248815656890958357687488726842509194970389870018560) * (24255299590714853560343715322201705140376986161623586376159061464323164521098256890786916136544587248459828508686906400384040675896405098613978309151686656000000000000000000000 : Int) = (34319822748271961460395284644795187165393899747902218082736943458010143706604054293079516096009605303715961434144017424188496343845280319022067775911266220965862741009037969729 : Int) * 254335250236334182868909716376929751692759386414106137079673640340141265608751258175137813747933771186410131383248815656890958357687488726842509194970389870018560 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogP6) / ((1 : Rat) - (q11EdgeS001G018082P01LogY ^ 2))))) + ((q11EdgeS001G018082P01LogK : Rat) * L2.lo)) = N3.frac (34319822748271961460395284644795187165393899747902218082736943458010143706604054293079516096009605303715961434144017424188496343845280319022067775911266220965862741009037969729) (24255299590714853560343715322201705140376986161623586376159061464323164521098256890786916136544587248459828508686906400384040675896405098613978309151686656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (23612812732716900330856157266731608467528774192114606025921371822556115403269108019509537358473764773854948177918505815644163495257639527785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16955683349088945524593981091795316779517292427607075805311576022676084373916750545009187583195584745760675425549921043792730557179165915122833946331359324667904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (254335250236334182868909716376929751692759386414106137079673640340141265608751258175137813747933771186410131383248815656890958357687488726842509194970389870018560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((676432479852963274605791798518047978245741918139761568747359949171205270668570349921145376148554711785548717702184386968648719885504786392 : Int) * 16955683349088945524593981091795316779517292427607075805311576022676084373916750545009187583195584745760675425549921043792730557179165915122833946331359324667904 + (36195606046854983640724419977633430728026378067010964603131939423406207472622468925659385982075297766384646211443146128346799011585503777 : Int) * 23612812732716900330856157266731608467528774192114606025921371822556115403269108019509537358473764773854948177918505815644163495257639527785) * (254335250236334182868909716376929751692759386414106137079673640340141265608751258175137813747933771186410131383248815656890958357687488726842509194970389870018560 : Int) = (7285901344273797038108853817960614760801885706076260722867680740287190041946438257722317219895621142902191863016402377250367668175198016137370629191018201247727 : Int) * 23612812732716900330856157266731608467528774192114606025921371822556115403269108019509537358473764773854948177918505815644163495257639527785 * 16955683349088945524593981091795316779517292427607075805311576022676084373916750545009187583195584745760675425549921043792730557179165915122833946331359324667904 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogP6) / ((1 : Rat) - (q11EdgeS001G018082P01LogY ^ 2))))) = N3.frac (7285901344273797038108853817960614760801885706076260722867680740287190041946438257722317219895621142902191863016402377250367668175198016137370629191018201247727) (254335250236334182868909716376929751692759386414106137079673640340141265608751258175137813747933771186410131383248815656890958357687488726842509194970389870018560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (254335250236334182868909716376929751692759386414106137079673640340141265608751258175137813747933771186410131383248815656890958357687488726842509194970389870018560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1131464653473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (36333607176619168981272816625275678813251340916300876725667662905734466515535894025019687678276253026630018769035545093841565479669641246691787027852912838574080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((7285901344273797038108853817960614760801885706076260722867680740287190041946438257722317219895621142902191863016402377250367668175198016137370629191018201247727 : Int) * 1131464653473 + (1 : Int) * 254335250236334182868909716376929751692759386414106137079673640340141265608751258175137813747933771186410131383248815656890958357687488726842509194970389870018560) * (36333607176619168981272816625275678813251340916300876725667662905734466515535894025019687678276253026630018769035545093841565479669641246691787027852912838574080 : Int) = (1040843049214083018015698248445535944723159085824677032582940006577954478450982353799727102694187692011595958579946391057554443120677807834917640773354270344921 : Int) * 254335250236334182868909716376929751692759386414106137079673640340141265608751258175137813747933771186410131383248815656890958357687488726842509194970389870018560 * 1131464653473 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogP6) / ((1 : Rat) - (q11EdgeS001G018082P01LogY ^ 2))))) + ((q11EdgeS001G018082P01LogUp - q11EdgeS001G018082P01LogDown) / q11EdgeS001G018082P01LogDown)) = N3.frac (1040843049214083018015698248445535944723159085824677032582940006577954478450982353799727102694187692011595958579946391057554443120677807834917640773354270344921) (36333607176619168981272816625275678813251340916300876725667662905734466515535894025019687678276253026630018769035545093841565479669641246691787027852912838574080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G018082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (36333607176619168981272816625275678813251340916300876725667662905734466515535894025019687678276253026630018769035545093841565479669641246691787027852912838574080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3465042798673550508620530760314529305768140880231940910879865923474737788728322412969559448077798178351404072669558057197720096556629299801996901307383808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1040843049214083018015698248445535944723159085824677032582940006577954478450982353799727102694187692011595958579946391057554443120677807834917640773354270344921 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 36333607176619168981272816625275678813251340916300876725667662905734466515535894025019687678276253026630018769035545093841565479669641246691787027852912838574080) * (3465042798673550508620530760314529305768140880231940910879865923474737788728322412969559448077798178351404072669558057197720096556629299801996901307383808000000000000000000000 : Int) = (4902831821184771220227176805316649745381328136997397685660770840020767734844594789258959959783541172587390695623786439995317359083195742503486668434790245095508029304952223113 : Int) * 36333607176619168981272816625275678813251340916300876725667662905734466515535894025019687678276253026630018769035545093841565479669641246691787027852912838574080 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogP6) / ((1 : Rat) - (q11EdgeS001G018082P01LogY ^ 2))))) + ((q11EdgeS001G018082P01LogUp - q11EdgeS001G018082P01LogDown) / q11EdgeS001G018082P01LogDown)) + ((q11EdgeS001G018082P01LogK : Rat) * L2.hi)) = N3.frac (4902831821184771220227176805316649745381328136997397685660770840020767734844594789258959959783541172587390695623786439995317359083195742503486668434790245095508029304952223113) (3465042798673550508620530760314529305768140880231940910879865923474737788728322412969559448077798178351404072669558057197720096556629299801996901307383808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (24255299590714853560343715322201705140376986161623586376159061464323164521098256890786916136544587248459828508686906400384040675896405098613978309151686656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1555744303788 : Int) * 24255299590714853560343715322201705140376986161623586376159061464323164521098256890786916136544587248459828508686906400384040675896405098613978309151686656000000000000000000000 ≤ (34319822748271961460395284644795187165393899747902218082736943458010143706604054293079516096009605303715961434144017424188496343845280319022067775911266220965862741009037969729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10257034992251136273654343430574904163727014933777587366666024250915793207275318217812192745061139475542515344609753726423059707753148421468138826809988367036446824523003592704 rfl
  have hInt114 : (34319822748271961460395284644795187165393899747902218082736943458010143706604054293079516096009605303715961434144017424188496343845280319022067775911266220965862741009037969729 : Int) * 1099511627776 < ((1555744303788 : Int)+1) * 24255299590714853560343715322201705140376986161623586376159061464323164521098256890786916136544587248459828508686906400384040675896405098613978309151686656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13998264598463717286689371891626800976649971227845999009493037213407371313822938672974723391483447772917313164077152673960980968143256677145839482341698288963553175476996407295 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogP6) / ((1 : Rat) - (q11EdgeS001G018082P01LogY ^ 2))))) + ((q11EdgeS001G018082P01LogK : Rat) * L2.lo))) = N3.frac (1555744303788) 1099511627776 := root129_rdn_cert (1555744303788 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3465042798673550508620530760314529305768140880231940910879865923474737788728322412969559448077798178351404072669558057197720096556629299801996901307383808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1555744303790 : Int)-1) * 3465042798673550508620530760314529305768140880231940910879865923474737788728322412969559448077798178351404072669558057197720096556629299801996901307383808000000000000000000000 < (4902831821184771220227176805316649745381328136997397685660770840020767734844594789258959959783541172587390695623786439995317359083195742503486668434790245095508029304952223113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1367436491566475229474787195586202173487713199905813924277724929727447101994938574567629997720112531865625994465047367686943615025351389860254232116385374765928732884559986687 rfl
  have hInt118 : (4902831821184771220227176805316649745381328136997397685660770840020767734844594789258959959783541172587390695623786439995317359083195742503486668434790245095508029304952223113 : Int) * 1099511627776 ≤ (1555744303790 : Int) * 3465042798673550508620530760314529305768140880231940910879865923474737788728322412969559448077798178351404072669558057197720096556629299801996901307383808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2097606307107075279145743564728327132280427680326126986602140993747290686733383838401929450357685646485778078204510689510776481531277909941742669190998433234071267115440013312 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogP6) / ((1 : Rat) - (q11EdgeS001G018082P01LogY ^ 2))))) + ((q11EdgeS001G018082P01LogUp - q11EdgeS001G018082P01LogDown) / q11EdgeS001G018082P01LogDown)) + ((q11EdgeS001G018082P01LogK : Rat) * L2.hi))) = N3.frac (1555744303790) 1099511627776 := root129_rup_cert (1555744303790 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G018082P01LogPositive.lo = N3.frac (388936075947) (274877906944) := rfl
  have hBridge121 : q11EdgeS001G018082P01LogPositive.hi = N3.frac (777872151895) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1555744303788 : Int) * 274877906944 = (388936075947 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogP6) / ((1 : Rat) - (q11EdgeS001G018082P01LogY ^ 2))))) + ((q11EdgeS001G018082P01LogK : Rat) * L2.lo))) = q11EdgeS001G018082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1555744303790 : Int) * 549755813888 = (777872151895 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G018082P01LogY * q11EdgeS001G018082P01LogP6) / ((1 : Rat) - (q11EdgeS001G018082P01LogY ^ 2))))) + ((q11EdgeS001G018082P01LogUp - q11EdgeS001G018082P01LogDown) / q11EdgeS001G018082P01LogDown)) + ((q11EdgeS001G018082P01LogK : Rat) * L2.hi))) = q11EdgeS001G018082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G018082P01LogValue : QI := ⟨((388936075947 : Rat) / 274877906944), ((777872151895 : Rat) / 549755813888)⟩
theorem q11EdgeS001G018082P01LogValue_exact : logI q11EdgeS001G018082P01LogArgument = q11EdgeS001G018082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G018082P01LogArgument q11EdgeS001G018082P01LogK q11EdgeS001G018082P01LogPositive q11EdgeS001G018082P01LogValue q11EdgeS001G018082P01LogK_exact q11EdgeS001G018082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P01LogArgument = N3.frac (25830357832065716046957936066386088450046529) (6275224484207532876625471754372064006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6275224484207532876625471754372064006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6275224484207532876625471754372064006249999 rfl
  have hInt7 : (0 : Int) * 6275224484207532876625471754372064006250000 < (25830357832065716046957936066386088450046529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25830357832065716046957936066386088450046528 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G018082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G018082P01LogPositive.lo = N3.frac (388936075947) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G018082P01LogPositive.hi = N3.frac (777872151895) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G018082P01LogValue.lo = N3.frac (388936075947) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G018082P01LogValue.hi = N3.frac (777872151895) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (388936075947 : Int) * 274877906944 = (388936075947 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G018082P01LogPositive.lo = q11EdgeS001G018082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (777872151895 : Int) * 549755813888 = (777872151895 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G018082P01LogPositive.hi = q11EdgeS001G018082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G018082P01AtanMagnitude : Rat := ((5075853088169031501023 : Rat) / 257047192925000000000)
def q11EdgeS001G018082P01AtanReduced : Rat := ((257047192925000000000 : Rat) / 5075853088169031501023)
def q11EdgeS001G018082P01AtanRatio : Rat := ((257047192925000000000 : Rat) / 5075853088169031501023)
def q11EdgeS001G018082P01AtanDown : Rat := ((55680566911 : Rat) / 1099511627776)
def q11EdgeS001G018082P01AtanUp : Rat := ((435004429 : Rat) / 8589934592)
def q11EdgeS001G018082P01AtanIndex : Nat := 0
theorem q11EdgeS001G018082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G018082P01AtanArgument = q11EdgeS001G018082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G018082P01AtanArgument = N3.frac (5075853088169031501023) (257047192925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (257047192925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 257047192924999999999 rfl
  have hInt5 : (0 : Int) * 257047192925000000000 ≤ (5075853088169031501023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5075853088169031501023 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G018082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G018082P01AtanMagnitude = N3.frac (5075853088169031501023) (257047192925000000000) := rfl
  have hInt8 : (257047192925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (257047192925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5075853088169031501023 : Int) * 257047192925000000000 = (5075853088169031501023 : Int) * 257047192925000000000 := rfl
  have hBridge11 : q11EdgeS001G018082P01AtanArgument = q11EdgeS001G018082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G018082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G018082P01AtanMagnitude = q11EdgeS001G018082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G018082P01AtanMagnitude = N3.frac (5075853088169031501023) (257047192925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (257047192925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 257047192924999999999 rfl
  have hInt5 : (1 : Int) * 257047192925000000000 < (5075853088169031501023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4818805895244031501022 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G018082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (257047192925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5075853088169031501023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5075853088169031501023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 257047192925000000000 * (5075853088169031501023 : Int) = (257047192925000000000 : Int) * 1 * (5075853088169031501023 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G018082P01AtanMagnitude) = N3.frac (257047192925000000000) (5075853088169031501023) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G018082P01AtanReduced = N3.frac (257047192925000000000) (5075853088169031501023) := rfl
  have hInt14 : (5075853088169031501023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5075853088169031501023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (257047192925000000000 : Int) * 5075853088169031501023 = (257047192925000000000 : Int) * 5075853088169031501023 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G018082P01AtanMagnitude) = q11EdgeS001G018082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G018082P01AtanIndex_exact : atIdx q11EdgeS001G018082P01AtanReduced = q11EdgeS001G018082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G018082P01AtanReduced = N3.frac (257047192925000000000) (5075853088169031501023) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5075853088169031501023 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5075853088169031501022 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (257047192925000000000 : Int) * 8 < (1 : Int) * 5075853088169031501023 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3019475544769031501022 rfl
  have hBridge13 : q11EdgeS001G018082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G018082P01AtanIndex]
theorem q11EdgeS001G018082P01AtanRatio_exact : (q11EdgeS001G018082P01AtanReduced - (q11EdgeS001G018082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G018082P01AtanReduced * ((q11EdgeS001G018082P01AtanIndex : Rat) / 4)) = q11EdgeS001G018082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G018082P01AtanReduced = N3.frac (257047192925000000000) (5075853088169031501023) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G018082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G018082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G018082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G018082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5075853088169031501023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5075853088169031501023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((257047192925000000000 : Int) * 1 - (0 : Int) * 5075853088169031501023) * (5075853088169031501023 : Int) = (257047192925000000000 : Int) * 5075853088169031501023 * 1 := rfl
  have hBridge16 : (q11EdgeS001G018082P01AtanReduced - ((q11EdgeS001G018082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (257047192925000000000) (5075853088169031501023) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5075853088169031501023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (257047192925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5075853088169031501023 * 1 := rfl
  have hBridge22 : (q11EdgeS001G018082P01AtanReduced * ((q11EdgeS001G018082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G018082P01AtanReduced * ((q11EdgeS001G018082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5075853088169031501023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5075853088169031501023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (257047192925000000000 : Int) * 1 * (5075853088169031501023 : Int) = (257047192925000000000 : Int) * 5075853088169031501023 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G018082P01AtanReduced - ((q11EdgeS001G018082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G018082P01AtanReduced * ((q11EdgeS001G018082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (257047192925000000000) (5075853088169031501023) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G018082P01AtanRatio = N3.frac (257047192925000000000) (5075853088169031501023) := rfl
  have hInt35 : (5075853088169031501023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5075853088169031501023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (257047192925000000000 : Int) * 5075853088169031501023 = (257047192925000000000 : Int) * 5075853088169031501023 := rfl
  have hBridge38 : ((q11EdgeS001G018082P01AtanReduced - ((q11EdgeS001G018082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G018082P01AtanReduced * ((q11EdgeS001G018082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G018082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G018082P01AtanDown_exact : rdn q11EdgeS001G018082P01AtanRatio = q11EdgeS001G018082P01AtanDown := by
  have hBridge1 : q11EdgeS001G018082P01AtanRatio = N3.frac (257047192925000000000) (5075853088169031501023) := rfl
  have hInt2 : 0 < (5075853088169031501023 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (55680566911 : Int) * 5075853088169031501023 ≤ (257047192925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2016519714022083550047 rfl
  have hInt4 : (257047192925000000000 : Int) * 1099511627776 < ((55680566911 : Int)+1) * 5075853088169031501023 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3059333374146947950975 rfl
  have hBridge5 : (rdn q11EdgeS001G018082P01AtanRatio) = N3.frac (55680566911) 1099511627776 := root129_rdn_cert (55680566911 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G018082P01AtanDown = N3.frac (55680566911) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55680566911 : Int) * 1099511627776 = (55680566911 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G018082P01AtanRatio) = q11EdgeS001G018082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G018082P01AtanUp_exact : rup q11EdgeS001G018082P01AtanRatio = q11EdgeS001G018082P01AtanUp := by
  have hBridge1 : q11EdgeS001G018082P01AtanRatio = N3.frac (257047192925000000000) (5075853088169031501023) := rfl
  have hInt2 : 0 < (5075853088169031501023 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((55680566912 : Int)-1) * 5075853088169031501023 < (257047192925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2016519714022083550046 rfl
  have hInt4 : (257047192925000000000 : Int) * 1099511627776 ≤ (55680566912 : Int) * 5075853088169031501023 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3059333374146947950976 rfl
  have hBridge5 : (rup q11EdgeS001G018082P01AtanRatio) = N3.frac (55680566912) 1099511627776 := root129_rup_cert (55680566912 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G018082P01AtanUp = N3.frac (435004429) (8589934592) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55680566912 : Int) * 8589934592 = (435004429 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G018082P01AtanRatio) = q11EdgeS001G018082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G018082P01AtanH0 : Rat := ((8939858870561375775419351583753644450498306945319547864715772734162767141131898390957173552867906096861362057006378968299973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G018082P01AtanH1 : Rat := ((2463275850259768775223093970405122202651735003959379039526189753641693690896161787885173463091316027 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G018082P01AtanH2 : Rat := ((1222186570521837772696211286309962421191466370117256712601074284924743498693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G018082P01AtanH3 : Rat := ((144400666756929314323711051485923523799734972324415 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G018082P01AtanH4 : Rat := ((13270281085977147789030647 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G018082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G018082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G018082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G018082P01AtanP1 : Rat := ((3100325531530348081921 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G018082P01AtanP2 : Rat := ((9612018401458935358674380738099283727050241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G018082P01AtanP3 : Rat := ((29800386059582660463179927833463517745440120863908034417550792961 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G018082P01AtanP4 : Rat := ((92390897749985187026105986907222136394044143300523369984891477435772702756458938158081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G018082P01AtanP5 : Rat := ((286441859175288865617510233265870282060719332834488368473954363305358740876125625502066705712145615036153601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G018082P01AtanP6 : Rat := ((888063009300168564969494701649297623851163031535748639528629923461999635877351378951866985531286027082116098505762050359887147521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G018082P01AtanH6_exact : hsum (-q11EdgeS001G018082P01AtanDown ^ 2) 6 0 = q11EdgeS001G018082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G018082P01AtanDown = N3.frac (55680566911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55680566911 : Int) * (55680566911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3100325531530348081921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanDown) = N3.frac (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P01AtanDown ^ 2) = (q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanDown) := pow_two q11EdgeS001G018082P01AtanDown
  have hBridge8 : (q11EdgeS001G018082P01AtanDown ^ 2) = N3.frac (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P01AtanDown ^ 2)) = N3.frac (-3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G018082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G018082P01AtanH5_exact : hsum (-q11EdgeS001G018082P01AtanDown ^ 2) 5 1 = q11EdgeS001G018082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G018082P01AtanDown = N3.frac (55680566911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55680566911 : Int) * (55680566911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3100325531530348081921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanDown) = N3.frac (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P01AtanDown ^ 2) = (q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanDown) := pow_two q11EdgeS001G018082P01AtanDown
  have hBridge8 : (q11EdgeS001G018082P01AtanDown ^ 2) = N3.frac (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P01AtanDown ^ 2)) = N3.frac (-3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3100325531530348081921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P01AtanDown ^ 2)) * q11EdgeS001G018082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G018082P01AtanDown ^ 2)) * q11EdgeS001G018082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G018082P01AtanDown ^ 2)) * q11EdgeS001G018082P01AtanH6)) = q11EdgeS001G018082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P01AtanDown ^ 2) 5 0 q11EdgeS001G018082P01AtanH6 q11EdgeS001G018082P01AtanH5 q11EdgeS001G018082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_30fc388ac619b20a : q11EdgeS001G018082P01AtanH4 = N3.frac (13270281085977147789030647) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G018082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P01AtanH4_exact : hsum (-q11EdgeS001G018082P01AtanDown ^ 2) 4 2 = q11EdgeS001G018082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G018082P01AtanDown = N3.frac (55680566911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55680566911 : Int) * (55680566911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3100325531530348081921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanDown) = N3.frac (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P01AtanDown ^ 2) = (q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanDown) := pow_two q11EdgeS001G018082P01AtanDown
  have hBridge8 : (q11EdgeS001G018082P01AtanDown ^ 2) = N3.frac (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P01AtanDown ^ 2)) = N3.frac (-3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P01AtanH4 = N3.frac (13270281085977147789030647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_30fc388ac619b20a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3100325531530348081921 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3100325531530348081921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P01AtanDown ^ 2)) * q11EdgeS001G018082P01AtanH5) = N3.frac (-3100325531530348081921) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3100325531530348081921 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13270281085977147789030647 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G018082P01AtanDown ^ 2)) * q11EdgeS001G018082P01AtanH5)) = N3.frac (13270281085977147789030647) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13270281085977147789030647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13270281085977147789030647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G018082P01AtanDown ^ 2)) * q11EdgeS001G018082P01AtanH5)) = q11EdgeS001G018082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P01AtanDown ^ 2) 4 1 q11EdgeS001G018082P01AtanH5 q11EdgeS001G018082P01AtanH4 q11EdgeS001G018082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_43f44c340913d3a1 : q11EdgeS001G018082P01AtanH3 = N3.frac (144400666756929314323711051485923523799734972324415) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G018082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P01AtanH3_exact : hsum (-q11EdgeS001G018082P01AtanDown ^ 2) 3 3 = q11EdgeS001G018082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G018082P01AtanDown = N3.frac (55680566911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55680566911 : Int) * (55680566911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3100325531530348081921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanDown) = N3.frac (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P01AtanDown ^ 2) = (q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanDown) := pow_two q11EdgeS001G018082P01AtanDown
  have hBridge8 : (q11EdgeS001G018082P01AtanDown ^ 2) = N3.frac (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P01AtanDown ^ 2)) = N3.frac (-3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P01AtanH3 = N3.frac (144400666756929314323711051485923523799734972324415) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_43f44c340913d3a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P01AtanH4 = N3.frac (13270281085977147789030647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_30fc388ac619b20a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3100325531530348081921 : Int) * (13270281085977147789030647 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-41142191261439225493392421855499306600335632887 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P01AtanDown ^ 2)) * q11EdgeS001G018082P01AtanH4) = N3.frac (-41142191261439225493392421855499306600335632887) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-41142191261439225493392421855499306600335632887 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144400666756929314323711051485923523799734972324415 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G018082P01AtanDown ^ 2)) * q11EdgeS001G018082P01AtanH4)) = N3.frac (144400666756929314323711051485923523799734972324415) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144400666756929314323711051485923523799734972324415 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144400666756929314323711051485923523799734972324415 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G018082P01AtanDown ^ 2)) * q11EdgeS001G018082P01AtanH4)) = q11EdgeS001G018082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P01AtanDown ^ 2) 3 2 q11EdgeS001G018082P01AtanH4 q11EdgeS001G018082P01AtanH3 q11EdgeS001G018082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1f5108b6e3217ff4 : q11EdgeS001G018082P01AtanH2 = N3.frac (1222186570521837772696211286309962421191466370117256712601074284924743498693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G018082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P01AtanH2_exact : hsum (-q11EdgeS001G018082P01AtanDown ^ 2) 2 4 = q11EdgeS001G018082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G018082P01AtanDown = N3.frac (55680566911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55680566911 : Int) * (55680566911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3100325531530348081921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanDown) = N3.frac (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P01AtanDown ^ 2) = (q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanDown) := pow_two q11EdgeS001G018082P01AtanDown
  have hBridge8 : (q11EdgeS001G018082P01AtanDown ^ 2) = N3.frac (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P01AtanDown ^ 2)) = N3.frac (-3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P01AtanH2 = N3.frac (1222186570521837772696211286309962421191466370117256712601074284924743498693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1f5108b6e3217ff4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P01AtanH3 = N3.frac (144400666756929314323711051485923523799734972324415) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_43f44c340913d3a1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3100325531530348081921 : Int) * (144400666756929314323711051485923523799734972324415 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-447689073916513541002776340976022055395994083509445075439762514208401215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P01AtanDown ^ 2)) * q11EdgeS001G018082P01AtanH3) = N3.frac (-447689073916513541002776340976022055395994083509445075439762514208401215) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-447689073916513541002776340976022055395994083509445075439762514208401215 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222186570521837772696211286309962421191466370117256712601074284924743498693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G018082P01AtanDown ^ 2)) * q11EdgeS001G018082P01AtanH3)) = N3.frac (1222186570521837772696211286309962421191466370117256712601074284924743498693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222186570521837772696211286309962421191466370117256712601074284924743498693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222186570521837772696211286309962421191466370117256712601074284924743498693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G018082P01AtanDown ^ 2)) * q11EdgeS001G018082P01AtanH3)) = q11EdgeS001G018082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P01AtanDown ^ 2) 2 3 q11EdgeS001G018082P01AtanH3 q11EdgeS001G018082P01AtanH2 q11EdgeS001G018082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5d9b0a70f85af28f : q11EdgeS001G018082P01AtanH1 = N3.frac (2463275850259768775223093970405122202651735003959379039526189753641693690896161787885173463091316027) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G018082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P01AtanH1_exact : hsum (-q11EdgeS001G018082P01AtanDown ^ 2) 1 5 = q11EdgeS001G018082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G018082P01AtanDown = N3.frac (55680566911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55680566911 : Int) * (55680566911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3100325531530348081921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanDown) = N3.frac (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P01AtanDown ^ 2) = (q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanDown) := pow_two q11EdgeS001G018082P01AtanDown
  have hBridge8 : (q11EdgeS001G018082P01AtanDown ^ 2) = N3.frac (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P01AtanDown ^ 2)) = N3.frac (-3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P01AtanH1 = N3.frac (2463275850259768775223093970405122202651735003959379039526189753641693690896161787885173463091316027) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5d9b0a70f85af28f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P01AtanH2 = N3.frac (1222186570521837772696211286309962421191466370117256712601074284924743498693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1f5108b6e3217ff4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3100325531530348081921 : Int) * (1222186570521837772696211286309962421191466370117256712601074284924743498693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3789176228882369943156100220710489714388719362554909762643303392970092380478047391347747320429253 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P01AtanDown ^ 2)) * q11EdgeS001G018082P01AtanH2) = N3.frac (-3789176228882369943156100220710489714388719362554909762643303392970092380478047391347747320429253) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3789176228882369943156100220710489714388719362554909762643303392970092380478047391347747320429253 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463275850259768775223093970405122202651735003959379039526189753641693690896161787885173463091316027 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G018082P01AtanDown ^ 2)) * q11EdgeS001G018082P01AtanH2)) = N3.frac (2463275850259768775223093970405122202651735003959379039526189753641693690896161787885173463091316027) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463275850259768775223093970405122202651735003959379039526189753641693690896161787885173463091316027 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463275850259768775223093970405122202651735003959379039526189753641693690896161787885173463091316027 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G018082P01AtanDown ^ 2)) * q11EdgeS001G018082P01AtanH2)) = q11EdgeS001G018082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P01AtanDown ^ 2) 1 4 q11EdgeS001G018082P01AtanH2 q11EdgeS001G018082P01AtanH1 q11EdgeS001G018082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_63309a6f6afd2c6e : q11EdgeS001G018082P01AtanH0 = N3.frac (8939858870561375775419351583753644450498306945319547864715772734162767141131898390957173552867906096861362057006378968299973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G018082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P01AtanH0_exact : hsum (-q11EdgeS001G018082P01AtanDown ^ 2) 0 6 = q11EdgeS001G018082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G018082P01AtanDown = N3.frac (55680566911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55680566911 : Int) * (55680566911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3100325531530348081921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanDown) = N3.frac (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P01AtanDown ^ 2) = (q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanDown) := pow_two q11EdgeS001G018082P01AtanDown
  have hBridge8 : (q11EdgeS001G018082P01AtanDown ^ 2) = N3.frac (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P01AtanDown ^ 2)) = N3.frac (-3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P01AtanH0 = N3.frac (8939858870561375775419351583753644450498306945319547864715772734162767141131898390957173552867906096861362057006378968299973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_63309a6f6afd2c6e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P01AtanH1 = N3.frac (2463275850259768775223093970405122202651735003959379039526189753641693690896161787885173463091316027) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5d9b0a70f85af28f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3100325531530348081921 : Int) * (2463275850259768775223093970405122202651735003959379039526189753641693690896161787885173463091316027 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-7636957009762487738408347236791694054123626833711607242461936250576869156456348434547596247771489064042433879191096247867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P01AtanDown ^ 2)) * q11EdgeS001G018082P01AtanH1) = N3.frac (-7636957009762487738408347236791694054123626833711607242461936250576869156456348434547596247771489064042433879191096247867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-7636957009762487738408347236791694054123626833711607242461936250576869156456348434547596247771489064042433879191096247867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8939858870561375775419351583753644450498306945319547864715772734162767141131898390957173552867906096861362057006378968299973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G018082P01AtanDown ^ 2)) * q11EdgeS001G018082P01AtanH1)) = N3.frac (8939858870561375775419351583753644450498306945319547864715772734162767141131898390957173552867906096861362057006378968299973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8939858870561375775419351583753644450498306945319547864715772734162767141131898390957173552867906096861362057006378968299973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8939858870561375775419351583753644450498306945319547864715772734162767141131898390957173552867906096861362057006378968299973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G018082P01AtanDown ^ 2)) * q11EdgeS001G018082P01AtanH1)) = q11EdgeS001G018082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P01AtanDown ^ 2) 0 5 q11EdgeS001G018082P01AtanH1 q11EdgeS001G018082P01AtanH0 q11EdgeS001G018082P01AtanH1_exact hBridge33
theorem q11EdgeS001G018082P01AtanP0_exact : (q11EdgeS001G018082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G018082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G018082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G018082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_70bd6f8f35e221cc : q11EdgeS001G018082P01AtanP1 = N3.frac (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G018082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P01AtanP1_exact : (q11EdgeS001G018082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G018082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G018082P01AtanP1 = N3.frac (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_70bd6f8f35e221cc
  have hBridge2 : q11EdgeS001G018082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G018082P01AtanDown = N3.frac (55680566911) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55680566911 : Int) * (55680566911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3100325531530348081921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanDown) = N3.frac (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P01AtanDown ^ 2) = (q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanDown) := pow_two q11EdgeS001G018082P01AtanDown
  have hBridge10 : (q11EdgeS001G018082P01AtanDown ^ 2) = N3.frac (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3100325531530348081921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3100325531530348081921 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P01AtanP0 * (q11EdgeS001G018082P01AtanDown ^ 2)) = N3.frac (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3100325531530348081921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3100325531530348081921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P01AtanP0 * (q11EdgeS001G018082P01AtanDown ^ 2)) = q11EdgeS001G018082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P01AtanDown ^ 2) 0 q11EdgeS001G018082P01AtanP0 q11EdgeS001G018082P01AtanP1 q11EdgeS001G018082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_91ec5c45ff4f54cb : q11EdgeS001G018082P01AtanP2 = N3.frac (9612018401458935358674380738099283727050241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G018082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P01AtanP2_exact : (q11EdgeS001G018082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G018082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G018082P01AtanP2 = N3.frac (9612018401458935358674380738099283727050241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_91ec5c45ff4f54cb
  have hBridge2 : q11EdgeS001G018082P01AtanP1 = N3.frac (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_70bd6f8f35e221cc
  have hBridge3 : q11EdgeS001G018082P01AtanDown = N3.frac (55680566911) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55680566911 : Int) * (55680566911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3100325531530348081921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanDown) = N3.frac (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P01AtanDown ^ 2) = (q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanDown) := pow_two q11EdgeS001G018082P01AtanDown
  have hBridge10 : (q11EdgeS001G018082P01AtanDown ^ 2) = N3.frac (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3100325531530348081921 : Int) * (3100325531530348081921 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (9612018401458935358674380738099283727050241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P01AtanP1 * (q11EdgeS001G018082P01AtanDown ^ 2)) = N3.frac (9612018401458935358674380738099283727050241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9612018401458935358674380738099283727050241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (9612018401458935358674380738099283727050241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P01AtanP1 * (q11EdgeS001G018082P01AtanDown ^ 2)) = q11EdgeS001G018082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P01AtanDown ^ 2) 1 q11EdgeS001G018082P01AtanP1 q11EdgeS001G018082P01AtanP2 q11EdgeS001G018082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e938eb2e04a2be03 : q11EdgeS001G018082P01AtanP3 = N3.frac (29800386059582660463179927833463517745440120863908034417550792961) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G018082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P01AtanP3_exact : (q11EdgeS001G018082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G018082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G018082P01AtanP3 = N3.frac (29800386059582660463179927833463517745440120863908034417550792961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e938eb2e04a2be03
  have hBridge2 : q11EdgeS001G018082P01AtanP2 = N3.frac (9612018401458935358674380738099283727050241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_91ec5c45ff4f54cb
  have hBridge3 : q11EdgeS001G018082P01AtanDown = N3.frac (55680566911) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55680566911 : Int) * (55680566911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3100325531530348081921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanDown) = N3.frac (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P01AtanDown ^ 2) = (q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanDown) := pow_two q11EdgeS001G018082P01AtanDown
  have hBridge10 : (q11EdgeS001G018082P01AtanDown ^ 2) = N3.frac (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9612018401458935358674380738099283727050241 : Int) * (3100325531530348081921 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (29800386059582660463179927833463517745440120863908034417550792961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P01AtanP2 * (q11EdgeS001G018082P01AtanDown ^ 2)) = N3.frac (29800386059582660463179927833463517745440120863908034417550792961) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29800386059582660463179927833463517745440120863908034417550792961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (29800386059582660463179927833463517745440120863908034417550792961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P01AtanP2 * (q11EdgeS001G018082P01AtanDown ^ 2)) = q11EdgeS001G018082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P01AtanDown ^ 2) 2 q11EdgeS001G018082P01AtanP2 q11EdgeS001G018082P01AtanP3 q11EdgeS001G018082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f302d4b8640329d5 : q11EdgeS001G018082P01AtanP4 = N3.frac (92390897749985187026105986907222136394044143300523369984891477435772702756458938158081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G018082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P01AtanP4_exact : (q11EdgeS001G018082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G018082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G018082P01AtanP4 = N3.frac (92390897749985187026105986907222136394044143300523369984891477435772702756458938158081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f302d4b8640329d5
  have hBridge2 : q11EdgeS001G018082P01AtanP3 = N3.frac (29800386059582660463179927833463517745440120863908034417550792961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e938eb2e04a2be03
  have hBridge3 : q11EdgeS001G018082P01AtanDown = N3.frac (55680566911) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55680566911 : Int) * (55680566911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3100325531530348081921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanDown) = N3.frac (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P01AtanDown ^ 2) = (q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanDown) := pow_two q11EdgeS001G018082P01AtanDown
  have hBridge10 : (q11EdgeS001G018082P01AtanDown ^ 2) = N3.frac (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29800386059582660463179927833463517745440120863908034417550792961 : Int) * (3100325531530348081921 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (92390897749985187026105986907222136394044143300523369984891477435772702756458938158081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P01AtanP3 * (q11EdgeS001G018082P01AtanDown ^ 2)) = N3.frac (92390897749985187026105986907222136394044143300523369984891477435772702756458938158081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92390897749985187026105986907222136394044143300523369984891477435772702756458938158081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (92390897749985187026105986907222136394044143300523369984891477435772702756458938158081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P01AtanP3 * (q11EdgeS001G018082P01AtanDown ^ 2)) = q11EdgeS001G018082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P01AtanDown ^ 2) 3 q11EdgeS001G018082P01AtanP3 q11EdgeS001G018082P01AtanP4 q11EdgeS001G018082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b4e195b8d9ce6375 : q11EdgeS001G018082P01AtanP5 = N3.frac (286441859175288865617510233265870282060719332834488368473954363305358740876125625502066705712145615036153601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G018082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P01AtanP5_exact : (q11EdgeS001G018082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G018082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G018082P01AtanP5 = N3.frac (286441859175288865617510233265870282060719332834488368473954363305358740876125625502066705712145615036153601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b4e195b8d9ce6375
  have hBridge2 : q11EdgeS001G018082P01AtanP4 = N3.frac (92390897749985187026105986907222136394044143300523369984891477435772702756458938158081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f302d4b8640329d5
  have hBridge3 : q11EdgeS001G018082P01AtanDown = N3.frac (55680566911) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55680566911 : Int) * (55680566911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3100325531530348081921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanDown) = N3.frac (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P01AtanDown ^ 2) = (q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanDown) := pow_two q11EdgeS001G018082P01AtanDown
  have hBridge10 : (q11EdgeS001G018082P01AtanDown ^ 2) = N3.frac (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92390897749985187026105986907222136394044143300523369984891477435772702756458938158081 : Int) * (3100325531530348081921 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (286441859175288865617510233265870282060719332834488368473954363305358740876125625502066705712145615036153601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P01AtanP4 * (q11EdgeS001G018082P01AtanDown ^ 2)) = N3.frac (286441859175288865617510233265870282060719332834488368473954363305358740876125625502066705712145615036153601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (286441859175288865617510233265870282060719332834488368473954363305358740876125625502066705712145615036153601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (286441859175288865617510233265870282060719332834488368473954363305358740876125625502066705712145615036153601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P01AtanP4 * (q11EdgeS001G018082P01AtanDown ^ 2)) = q11EdgeS001G018082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P01AtanDown ^ 2) 4 q11EdgeS001G018082P01AtanP4 q11EdgeS001G018082P01AtanP5 q11EdgeS001G018082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2affac58bc8be81d : q11EdgeS001G018082P01AtanP6 = N3.frac (888063009300168564969494701649297623851163031535748639528629923461999635877351378951866985531286027082116098505762050359887147521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G018082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P01AtanP6_exact : (q11EdgeS001G018082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G018082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G018082P01AtanP6 = N3.frac (888063009300168564969494701649297623851163031535748639528629923461999635877351378951866985531286027082116098505762050359887147521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2affac58bc8be81d
  have hBridge2 : q11EdgeS001G018082P01AtanP5 = N3.frac (286441859175288865617510233265870282060719332834488368473954363305358740876125625502066705712145615036153601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b4e195b8d9ce6375
  have hBridge3 : q11EdgeS001G018082P01AtanDown = N3.frac (55680566911) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55680566911 : Int) * (55680566911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3100325531530348081921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanDown) = N3.frac (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P01AtanDown ^ 2) = (q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanDown) := pow_two q11EdgeS001G018082P01AtanDown
  have hBridge10 : (q11EdgeS001G018082P01AtanDown ^ 2) = N3.frac (3100325531530348081921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (286441859175288865617510233265870282060719332834488368473954363305358740876125625502066705712145615036153601 : Int) * (3100325531530348081921 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (888063009300168564969494701649297623851163031535748639528629923461999635877351378951866985531286027082116098505762050359887147521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P01AtanP5 * (q11EdgeS001G018082P01AtanDown ^ 2)) = N3.frac (888063009300168564969494701649297623851163031535748639528629923461999635877351378951866985531286027082116098505762050359887147521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (888063009300168564969494701649297623851163031535748639528629923461999635877351378951866985531286027082116098505762050359887147521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (888063009300168564969494701649297623851163031535748639528629923461999635877351378951866985531286027082116098505762050359887147521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P01AtanP5 * (q11EdgeS001G018082P01AtanDown ^ 2)) = q11EdgeS001G018082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P01AtanDown ^ 2) 5 q11EdgeS001G018082P01AtanP5 q11EdgeS001G018082P01AtanP6 q11EdgeS001G018082P01AtanP5_exact hBridge19
def q11EdgeS001G018082P01AtanSeries : QI := ⟨((7823071808043161777902273535703899317169458740376646743746820303855060019754632022954761432565228768296647441576393113812208501629243175791631405058887189648649 : Rat) / (45045 * 2 ^ 520)), ((7823071808183781284024870452684297247349698751291922265999253219734787362436065710564866649816190497858841319606506285662678217197600811126263225177649194609399 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G018082P01AtanShifted : QI := ⟨((7823071808043161777902273535703899317169458740376646743746820303855060019754632022954761432565228768296647441576393113812208501629243175791631405058887189648649 : Rat) / (45045 * 2 ^ 520)), ((7823071808183781284024870452684297247349698751291922265999253219734787362436065710564866649816190497858841319606506285662678217197600811126263225177649194609399 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G018082P01AtanPositive : QI := ⟨((4483061342514765911186380101521331468131688512262781447556269439506452077641062001996848092123744588792154218203902087737661874410656730758852562387177128640987194670306155557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4483061342517448015428622131540745534765077781417364976378828552028903770662776550182342270876478396770438016909272060403884456206061751920129135949653860809415491575078593499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G018082P01AtanValue : QI := ⟨((835737892153 : Rat) / 549755813888), ((417868946077 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_f6be87a13ad67277 : q11EdgeS001G018082P01AtanSeries.lo = N3.frac (7823071808043161777902273535703899317169458740376646743746820303855060019754632022954761432565228768296647441576393113812208501629243175791631405058887189648649) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4f70898053d90523 : q11EdgeS001G018082P01AtanSeries.hi = N3.frac (7823071808183781284024870452684297247349698751291922265999253219734787362436065710564866649816190497858841319606506285662678217197600811126263225177649194609399) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P01AtanSeries_exact : atser q11EdgeS001G018082P01AtanRatio = q11EdgeS001G018082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G018082P01AtanRatio q11EdgeS001G018082P01AtanDown q11EdgeS001G018082P01AtanUp q11EdgeS001G018082P01AtanH0 q11EdgeS001G018082P01AtanP6 q11EdgeS001G018082P01AtanSeries
    q11EdgeS001G018082P01AtanDown_exact q11EdgeS001G018082P01AtanUp_exact q11EdgeS001G018082P01AtanH0_exact q11EdgeS001G018082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P01AtanDown = N3.frac (55680566911) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G018082P01AtanUp = N3.frac (435004429) (8589934592) := rfl
  have hBridge6 : q11EdgeS001G018082P01AtanH0 = N3.frac (8939858870561375775419351583753644450498306945319547864715772734162767141131898390957173552867906096861362057006378968299973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_63309a6f6afd2c6e
  have hBridge7 : q11EdgeS001G018082P01AtanP6 = N3.frac (888063009300168564969494701649297623851163031535748639528629923461999635877351378951866985531286027082116098505762050359887147521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2affac58bc8be81d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (55680566911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55680566911 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G018082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (55680566911 : Int) * (8939858870561375775419351583753644450498306945319547864715772734162767141131898390957173552867906096861362057006378968299973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (497776410017189571995451714943428620366074807161081103157573759721619371366706848634144139345901041370753917105740280498249794545993403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanH0) = N3.frac (497776410017189571995451714943428620366074807161081103157573759721619371366706848634144139345901041370753917105740280498249794545993403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (55680566911 : Int) * (888063009300168564969494701649297623851163031535748639528629923461999635877351378951866985531286027082116098505762050359887147521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (49447851810522051065362800409043698400997992682595855211751097953482679491326499645187546736246640514825123514320350964108247947951968277631 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanP6) = N3.frac (49447851810522051065362800409043698400997992682595855211751097953482679491326499645187546736246640514825123514320350964108247947951968277631) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (49447851810522051065362800409043698400997992682595855211751097953482679491326499645187546736246640514825123514320350964108247947951968277631 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (49447851810522051065362800409043698400997992682595855211751097953482679491326499645187546736246640514825123514320350964108247947951968277631 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanP6) / (13 : Rat)) = N3.frac (49447851810522051065362800409043698400997992682595855211751097953482679491326499645187546736246640514825123514320350964108247947951968277631) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((497776410017189571995451714943428620366074807161081103157573759721619371366706848634144139345901041370753917105740280498249794545993403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (49447851810522051065362800409043698400997992682595855211751097953482679491326499645187546736246640514825123514320350964108247947951968277631 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7823071808043161777902273535703899317169458740376646743746820303855060019754632022954761432565228768296647441576393113812208501629243175791631405058887189648649 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanH0) - ((q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanP6) / (13 : Rat))) = N3.frac (7823071808043161777902273535703899317169458740376646743746820303855060019754632022954761432565228768296647441576393113812208501629243175791631405058887189648649) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((497776410017189571995451714943428620366074807161081103157573759721619371366706848634144139345901041370753917105740280498249794545993403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (49447851810522051065362800409043698400997992682595855211751097953482679491326499645187546736246640514825123514320350964108247947951968277631 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7823071808043162120575886582621713200133665575049476662662909594244336637189740840589730307457871309446346323765611881550314455869275357061789684366027353631479 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanH0) + ((q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanP6) / (13 : Rat))) = N3.frac (7823071808043162120575886582621713200133665575049476662662909594244336637189740840589730307457871309446346323765611881550314455869275357061789684366027353631479) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((435004429 : Int) * 1099511627776 - (55680566911 : Int) * 8589934592) * (1099511627776 : Int) = (1 : Int) * 8589934592 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G018082P01AtanUp - q11EdgeS001G018082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((7823071808043162120575886582621713200133665575049476662662909594244336637189740840589730307457871309446346323765611881550314455869275357061789684366027353631479 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7823071808183781284024870452684297247349698751291922265999253219734787362436065710564866649816190497858841319606506285662678217197600811126263225177649194609399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanH0) + ((q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G018082P01AtanUp - q11EdgeS001G018082P01AtanDown)) = N3.frac (7823071808183781284024870452684297247349698751291922265999253219734787362436065710564866649816190497858841319606506285662678217197600811126263225177649194609399) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G018082P01AtanSeries.lo = N3.frac (7823071808043161777902273535703899317169458740376646743746820303855060019754632022954761432565228768296647441576393113812208501629243175791631405058887189648649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f6be87a13ad67277
  have hBridge52 : q11EdgeS001G018082P01AtanSeries.hi = N3.frac (7823071808183781284024870452684297247349698751291922265999253219734787362436065710564866649816190497858841319606506285662678217197600811126263225177649194609399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f70898053d90523
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (7823071808043161777902273535703899317169458740376646743746820303855060019754632022954761432565228768296647441576393113812208501629243175791631405058887189648649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7823071808043161777902273535703899317169458740376646743746820303855060019754632022954761432565228768296647441576393113812208501629243175791631405058887189648649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanH0) - ((q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanP6) / (13 : Rat))) = q11EdgeS001G018082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (7823071808183781284024870452684297247349698751291922265999253219734787362436065710564866649816190497858841319606506285662678217197600811126263225177649194609399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7823071808183781284024870452684297247349698751291922265999253219734787362436065710564866649816190497858841319606506285662678217197600811126263225177649194609399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanH0) + ((q11EdgeS001G018082P01AtanDown * q11EdgeS001G018082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G018082P01AtanUp - q11EdgeS001G018082P01AtanDown)) = q11EdgeS001G018082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e991b78571155379 : q11EdgeS001G018082P01AtanShifted.lo = N3.frac (7823071808043161777902273535703899317169458740376646743746820303855060019754632022954761432565228768296647441576393113812208501629243175791631405058887189648649) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_18306b0367753b47 : q11EdgeS001G018082P01AtanShifted.hi = N3.frac (7823071808183781284024870452684297247349698751291922265999253219734787362436065710564866649816190497858841319606506285662678217197600811126263225177649194609399) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P01AtanShifted_exact : atanS q11EdgeS001G018082P01AtanReduced = q11EdgeS001G018082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G018082P01AtanReduced q11EdgeS001G018082P01AtanRatio q11EdgeS001G018082P01AtanIndex q11EdgeS001G018082P01AtanSeries q11EdgeS001G018082P01AtanShifted
    q11EdgeS001G018082P01AtanIndex_exact q11EdgeS001G018082P01AtanRatio_exact q11EdgeS001G018082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P01AtanSeries.lo = N3.frac (7823071808043161777902273535703899317169458740376646743746820303855060019754632022954761432565228768296647441576393113812208501629243175791631405058887189648649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f6be87a13ad67277
  have hBridge5 : q11EdgeS001G018082P01AtanSeries.hi = N3.frac (7823071808183781284024870452684297247349698751291922265999253219734787362436065710564866649816190497858841319606506285662678217197600811126263225177649194609399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f70898053d90523
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7823071808043161777902273535703899317169458740376646743746820303855060019754632022954761432565228768296647441576393113812208501629243175791631405058887189648649 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7823071808043161777902273535703899317169458740376646743746820303855060019754632022954761432565228768296647441576393113812208501629243175791631405058887189648649 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G018082P01AtanSeries.lo) = N3.frac (7823071808043161777902273535703899317169458740376646743746820303855060019754632022954761432565228768296647441576393113812208501629243175791631405058887189648649) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7823071808183781284024870452684297247349698751291922265999253219734787362436065710564866649816190497858841319606506285662678217197600811126263225177649194609399 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7823071808183781284024870452684297247349698751291922265999253219734787362436065710564866649816190497858841319606506285662678217197600811126263225177649194609399 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G018082P01AtanSeries.hi) = N3.frac (7823071808183781284024870452684297247349698751291922265999253219734787362436065710564866649816190497858841319606506285662678217197600811126263225177649194609399) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G018082P01AtanShifted.lo = N3.frac (7823071808043161777902273535703899317169458740376646743746820303855060019754632022954761432565228768296647441576393113812208501629243175791631405058887189648649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e991b78571155379
  have hBridge17 : q11EdgeS001G018082P01AtanShifted.hi = N3.frac (7823071808183781284024870452684297247349698751291922265999253219734787362436065710564866649816190497858841319606506285662678217197600811126263225177649194609399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18306b0367753b47
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (7823071808043161777902273535703899317169458740376646743746820303855060019754632022954761432565228768296647441576393113812208501629243175791631405058887189648649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7823071808043161777902273535703899317169458740376646743746820303855060019754632022954761432565228768296647441576393113812208501629243175791631405058887189648649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G018082P01AtanSeries.lo) = q11EdgeS001G018082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (7823071808183781284024870452684297247349698751291922265999253219734787362436065710564866649816190497858841319606506285662678217197600811126263225177649194609399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7823071808183781284024870452684297247349698751291922265999253219734787362436065710564866649816190497858841319606506285662678217197600811126263225177649194609399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G018082P01AtanSeries.hi) = q11EdgeS001G018082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G018082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_66e1716061ad66a0 : q11EdgeS001G018082P01AtanPositive.lo = N3.frac (4483061342514765911186380101521331468131688512262781447556269439506452077641062001996848092123744588792154218203902087737661874410656730758852562387177128640987194670306155557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_52f2dd1487bb32c1 : q11EdgeS001G018082P01AtanPositive.hi = N3.frac (4483061342517448015428622131540745534765077781417364976378828552028903770662776550182342270876478396770438016909272060403884456206061751920129135949653860809415491575078593499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P01AtanPositive_exact : atanP q11EdgeS001G018082P01AtanMagnitude = q11EdgeS001G018082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G018082P01AtanMagnitude q11EdgeS001G018082P01AtanReduced q11EdgeS001G018082P01AtanShifted q11EdgeS001G018082P01AtanPositive
    q11EdgeS001G018082P01AtanReduced_exact q11EdgeS001G018082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P01AtanMagnitude = N3.frac (5075853088169031501023) (257047192925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (257047192925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 257047192924999999999 rfl
  have hInt7 : (1 : Int) * 257047192925000000000 < (5075853088169031501023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4818805895244031501022 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G018082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G018082P01AtanShifted.lo = N3.frac (7823071808043161777902273535703899317169458740376646743746820303855060019754632022954761432565228768296647441576393113812208501629243175791631405058887189648649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e991b78571155379
  have hBridge24 : q11EdgeS001G018082P01AtanShifted.hi = N3.frac (7823071808183781284024870452684297247349698751291922265999253219734787362436065710564866649816190497858841319606506285662678217197600811126263225177649194609399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18306b0367753b47
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (7823071808183781284024870452684297247349698751291922265999253219734787362436065710564866649816190497858841319606506285662678217197600811126263225177649194609399 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4483061342514765911186380101521331468131688512262781447556269439506452077641062001996848092123744588792154218203902087737661874410656730758852562387177128640987194670306155557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G018082P01AtanShifted.hi) = N3.frac (4483061342514765911186380101521331468131688512262781447556269439506452077641062001996848092123744588792154218203902087737661874410656730758852562387177128640987194670306155557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (7823071808043161777902273535703899317169458740376646743746820303855060019754632022954761432565228768296647441576393113812208501629243175791631405058887189648649 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4483061342517448015428622131540745534765077781417364976378828552028903770662776550182342270876478396770438016909272060403884456206061751920129135949653860809415491575078593499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G018082P01AtanShifted.lo) = N3.frac (4483061342517448015428622131540745534765077781417364976378828552028903770662776550182342270876478396770438016909272060403884456206061751920129135949653860809415491575078593499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G018082P01AtanPositive.lo = N3.frac (4483061342514765911186380101521331468131688512262781447556269439506452077641062001996848092123744588792154218203902087737661874410656730758852562387177128640987194670306155557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66e1716061ad66a0
  have hBridge46 : q11EdgeS001G018082P01AtanPositive.hi = N3.frac (4483061342517448015428622131540745534765077781417364976378828552028903770662776550182342270876478396770438016909272060403884456206061751920129135949653860809415491575078593499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52f2dd1487bb32c1
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4483061342514765911186380101521331468131688512262781447556269439506452077641062001996848092123744588792154218203902087737661874410656730758852562387177128640987194670306155557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4483061342514765911186380101521331468131688512262781447556269439506452077641062001996848092123744588792154218203902087737661874410656730758852562387177128640987194670306155557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G018082P01AtanShifted.hi) = q11EdgeS001G018082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4483061342517448015428622131540745534765077781417364976378828552028903770662776550182342270876478396770438016909272060403884456206061751920129135949653860809415491575078593499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4483061342517448015428622131540745534765077781417364976378828552028903770662776550182342270876478396770438016909272060403884456206061751920129135949653860809415491575078593499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G018082P01AtanShifted.lo) = q11EdgeS001G018082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G018082P01AtanValue_exact : atanI q11EdgeS001G018082P01AtanArgument = q11EdgeS001G018082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G018082P01AtanArgument q11EdgeS001G018082P01AtanMagnitude q11EdgeS001G018082P01AtanPositive q11EdgeS001G018082P01AtanValue
    q11EdgeS001G018082P01AtanMagnitude_exact q11EdgeS001G018082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P01AtanArgument = N3.frac (5075853088169031501023) (257047192925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (257047192925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 257047192924999999999 rfl
  have hInt7 : (0 : Int) * 257047192925000000000 ≤ (5075853088169031501023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5075853088169031501023 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G018082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G018082P01AtanPositive.lo = N3.frac (4483061342514765911186380101521331468131688512262781447556269439506452077641062001996848092123744588792154218203902087737661874410656730758852562387177128640987194670306155557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66e1716061ad66a0
  have hBridge10 : q11EdgeS001G018082P01AtanPositive.hi = N3.frac (4483061342517448015428622131540745534765077781417364976378828552028903770662776550182342270876478396770438016909272060403884456206061751920129135949653860809415491575078593499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52f2dd1487bb32c1
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1671475784306 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4483061342514765911186380101521331468131688512262781447556269439506452077641062001996848092123744588792154218203902087737661874410656730758852562387177128640987194670306155557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1976288365670489206109906108145044345409172441157689314084076440009528891390644540888476777854543554234538991190722217235237810087401083348246091668010973120112748749737951232 rfl
  have hInt13 : (4483061342514765911186380101521331468131688512262781447556269439506452077641062001996848092123744588792154218203902087737661874410656730758852562387177128640987194670306155557 : Int) * 1099511627776 < ((1671475784306 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 972709232983145004584976489726939730822800378122507754761420753508278045790326765605861248321863500942694822539796650736966016334787067253497578837257865279887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G018082P01AtanPositive.lo) = N3.frac (1671475784306) 1099511627776 := root129_rdn_cert (1671475784306 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1671475784308 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4483061342517448015428622131540745534765077781417364976378828552028903770662776550182342270876478396770438016909272060403884456206061751920129135949653860809415491575078593499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1976295568269304441823640796102623829184322768927674724781385587124144944062764905784801371907971672487365256011220992258113397904144148561101441796521060025878453218101428223 rfl
  have hInt17 : (4483061342517448015428622131540745534765077781417364976378828552028903770662776550182342270876478396770438016909272060403884456206061751920129135949653860809415491575078593499 : Int) * 1099511627776 ≤ (1671475784308 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 972702030384329768871241801769360247047650050352522344064111606393661993118206400709536654268435382689868557719297875714090428518044002040642228708747778374121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G018082P01AtanPositive.hi) = N3.frac (1671475784308) 1099511627776 := root129_rup_cert (1671475784308 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G018082P01AtanValue.lo = N3.frac (835737892153) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G018082P01AtanValue.hi = N3.frac (417868946077) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1671475784306 : Int) * 549755813888 = (835737892153 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G018082P01AtanPositive.lo) = q11EdgeS001G018082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1671475784308 : Int) * 274877906944 = (417868946077 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G018082P01AtanPositive.hi) = q11EdgeS001G018082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G018082P01 : EV := ⟨⟨((-240105279051 : Rat) / 549755813888), ((-240105279049 : Rat) / 549755813888)⟩, ⟨((388936075947 : Rat) / 549755813888), ((777872151895 : Rat) / 1099511627776)⟩, ⟨((835737892153 : Rat) / 549755813888), ((417868946077 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G018082P01AtU_exact : edge q11EdgeS001G018082P01U q11EdgeS001G018082Y = q11EdgeS001G018082P01 := by
  refine q11Edge082_exact q11EdgeS001G018082P01U q11EdgeS001G018082Y q11EdgeS001G018082P01LogArgument q11EdgeS001G018082P01AtanArgument q11EdgeS001G018082P01LogValue q11EdgeS001G018082P01AtanValue q11EdgeS001G018082P01
    q11EdgeS001G018082P01LogArgument_exact q11EdgeS001G018082P01AtanArgument_exact q11EdgeS001G018082P01LogValue_exact q11EdgeS001G018082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P01U = N3.frac (5075853088169031501023) (2505039816890648322500) := rfl
  have hBridge5 : q11EdgeS001G018082Y = N3.frac (102818877170000000) (1002015926756259329) := rfl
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
  have hInt17 : 0 < (2505039816890648322500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2505039816890648322499 rfl
  have hInt18 : (0 : Int) * 2505039816890648322500 ≤ (5075853088169031501023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5075853088169031501023 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G018082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002015926756259329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002015926756259328 rfl
  have hInt22 : (0 : Int) * 1002015926756259329 ≤ (102818877170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102818877170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G018082P01LogValue.lo = N3.frac (388936075947) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G018082P01LogValue.hi = N3.frac (777872151895) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (388936075947 : Int) * (549755813888 : Int) = (388936075947 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P01LogValue.lo) = N3.frac (388936075947) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (777872151895 : Int) * (1099511627776 : Int) = (777872151895 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P01LogValue.hi) = N3.frac (777872151895) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G018082P01AtanValue.lo = N3.frac (835737892153) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G018082P01AtanValue.hi = N3.frac (417868946077) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((388936075947 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-160819737941 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P01LogValue.lo) - (1 : Rat)) = N3.frac (-160819737941) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2505039816890648322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1377160203356564858031969402880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5075853088169031501023 : Int) * (-160819737941 : Int) * (1377160203356564858031969402880000 : Int) = (-816297363466359213506292733413643 : Int) * 2505039816890648322500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P01LogValue.lo) - (1 : Rat))) = N3.frac (-816297363466359213506292733413643) (1377160203356564858031969402880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4303625635489265181349904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (102818877170000000 : Int) * (835737892153 : Int) * (4303625635489265181349904384 : Int) = (671325247496828233179765625 : Int) * 1002015926756259329 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G018082Y * q11EdgeS001G018082P01AtanValue.lo) = N3.frac (671325247496828233179765625) (4303625635489265181349904384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1377160203356564858031969402880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4303625635489265181349904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1377160203356564858031969402880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-816297363466359213506292733413643 : Int) * 4303625635489265181349904384 + (671325247496828233179765625 : Int) * 1377160203356564858031969402880000) * (1377160203356564858031969402880000 : Int) = (-601473284267374178888767733413643 : Int) * 1377160203356564858031969402880000 * 4303625635489265181349904384 := rfl
  have hBridge57 : ((q11EdgeS001G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P01AtanValue.lo)) = N3.frac (-601473284267374178888767733413643) (1377160203356564858031969402880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((777872151895 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-321639475881 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P01LogValue.hi) - (1 : Rat)) = N3.frac (-321639475881) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2505039816890648322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2754320406713129716063938805760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5075853088169031501023 : Int) * (-321639475881 : Int) * (2754320406713129716063938805760000 : Int) = (-1632594726927642573924416435326263 : Int) * 2505039816890648322500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P01LogValue.hi) - (1 : Rat))) = N3.frac (-1632594726927642573924416435326263) (2754320406713129716063938805760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2151812817744632590674952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (102818877170000000 : Int) * (417868946077 : Int) * (2151812817744632590674952192 : Int) = (335662623748815752828828125 : Int) * 1002015926756259329 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G018082Y * q11EdgeS001G018082P01AtanValue.hi) = N3.frac (335662623748815752828828125) (2151812817744632590674952192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2754320406713129716063938805760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2151812817744632590674952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2754320406713129716063938805760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1632594726927642573924416435326263 : Int) * 2151812817744632590674952192 + (335662623748815752828828125 : Int) * 2754320406713129716063938805760000) * (2754320406713129716063938805760000 : Int) = (-1202946568529158410303516435326263 : Int) * 2754320406713129716063938805760000 * 2151812817744632590674952192 := rfl
  have hBridge77 : ((q11EdgeS001G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P01AtanValue.hi)) = N3.frac (-1202946568529158410303516435326263) (2754320406713129716063938805760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1377160203356564858031969402880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-480210558102 : Int) * 1377160203356564858031969402880000 ≤ (-601473284267374178888767733413643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1122469141831998906771846077612032 rfl
  have hInt80 : (-601473284267374178888767733413643 : Int) * 1099511627776 < ((-480210558102 : Int)+1) * 1377160203356564858031969402880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254691061524565951260123325267967 rfl
  have hBridge81 : (rdn ((q11EdgeS001G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P01AtanValue.lo))) = N3.frac (-480210558102) 1099511627776 := root129_rdn_cert (-480210558102 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2754320406713129716063938805760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-480210558098 : Int)-1) * 2754320406713129716063938805760000 < (-1202946568529158410303516435326263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128189309865613459844695077158911 rfl
  have hInt84 : (-1202946568529158410303516435326263 : Int) * 1099511627776 ≤ (-480210558098 : Int) * 2754320406713129716063938805760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2626131096847516256219243728601088 rfl
  have hBridge85 : (rup ((q11EdgeS001G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P01AtanValue.hi))) = N3.frac (-480210558098) 1099511627776 := root129_rup_cert (-480210558098 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G018082P01.g.lo = N3.frac (-240105279051) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-480210558102 : Int) * 549755813888 = (-240105279051 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P01AtanValue.lo))) = q11EdgeS001G018082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G018082P01.g.hi = N3.frac (-240105279049) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-480210558098 : Int) * 549755813888 = (-240105279049 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P01AtanValue.hi))) = q11EdgeS001G018082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G018082P01.l.lo = N3.frac (388936075947) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (388936075947 : Int) * 549755813888 = (388936075947 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P01LogValue.lo) = q11EdgeS001G018082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G018082P01.l.hi = N3.frac (777872151895) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (777872151895 : Int) * 1099511627776 = (777872151895 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P01LogValue.hi) = q11EdgeS001G018082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G018082P01.a.lo = N3.frac (835737892153) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (835737892153 : Int) * 549755813888 = (835737892153 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G018082P01AtanValue.lo = q11EdgeS001G018082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G018082P01.a.hi = N3.frac (417868946077) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (417868946077 : Int) * 274877906944 = (417868946077 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G018082P01AtanValue.hi = q11EdgeS001G018082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G018082P01_exact : edge (q11EdgeS001G018082X - pinnedEdge 1) q11EdgeS001G018082Y = q11EdgeS001G018082P01 := by
  rw [q11EdgeS001G018082P01U_exact]
  exact q11EdgeS001G018082P01AtU_exact

end Li2Lean.P0.Q11Data
end
