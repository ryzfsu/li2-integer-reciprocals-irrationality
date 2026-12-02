/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G003.Coordinates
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
def q11EdgeS000G003082P01U : Rat := ((5078490538002987211823 : Rat) / 2500018015988219322500)
def q11EdgeS000G003082P01LogArgument : Rat := ((25791302338695422870761848384982475470983329 : Rat) / 6250090080265672444018767104362359006250000)
def q11EdgeS000G003082P01AtanArgument : Rat := ((5078490538002987211823 : Rat) / 15368607925000000000)
theorem q11EdgeS000G003082P01U_exact : q11EdgeS000G003082X - pinnedEdge 1 = q11EdgeS000G003082P01U := by
  have hBridge1 : q11EdgeS000G003082X = N3.frac (12031994587997138915521) (5000036031976438645000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2500018015988219322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031994587997138915521 : Int) * 32 - (12 : Int) * 5000036031976438645000) * (2500018015988219322500 : Int) = (5078490538002987211823 : Int) * 5000036031976438645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G003082X - pinnedEdge 1) = N3.frac (5078490538002987211823) (2500018015988219322500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G003082P01U = N3.frac (5078490538002987211823) (2500018015988219322500) := rfl
  have hInt9 : (2500018015988219322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2500018015988219322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5078490538002987211823 : Int) * 2500018015988219322500 = (5078490538002987211823 : Int) * 2500018015988219322500 := rfl
  have hBridge12 : (q11EdgeS000G003082X - pinnedEdge 1) = q11EdgeS000G003082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G003082P01LogArgument_exact : q11EdgeS000G003082P01U ^ 2 + q11EdgeS000G003082Y ^ 2 = q11EdgeS000G003082P01LogArgument := by
  have hBridge1 : q11EdgeS000G003082P01U = N3.frac (5078490538002987211823) (2500018015988219322500) := rfl
  have hInt2 : (2500018015988219322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2500018015988219322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6250090080265672444018767104362359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5078490538002987211823 : Int) * (5078490538002987211823 : Int) * (6250090080265672444018767104362359006250000 : Int) = (25791066144585870497956223384982475470983329 : Int) * 2500018015988219322500 * 2500018015988219322500 := rfl
  have hBridge6 : (q11EdgeS000G003082P01U * q11EdgeS000G003082P01U) = N3.frac (25791066144585870497956223384982475470983329) (6250090080265672444018767104362359006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P01U ^ 2) = (q11EdgeS000G003082P01U * q11EdgeS000G003082P01U) := pow_two q11EdgeS000G003082P01U
  have hBridge8 : (q11EdgeS000G003082P01U ^ 2) = N3.frac (25791066144585870497956223384982475470983329) (6250090080265672444018767104362359006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082Y = N3.frac (6147443170000000) (1000007206395287729) := rfl
  have hInt10 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000014412842507591043002736697977441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6147443170000000 : Int) * (6147443170000000 : Int) * (1000014412842507591043002736697977441 : Int) = (37791057528379648900000000000000 : Int) * 1000007206395287729 * 1000007206395287729 := rfl
  have hBridge14 : (q11EdgeS000G003082Y * q11EdgeS000G003082Y) = N3.frac (37791057528379648900000000000000) (1000014412842507591043002736697977441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G003082Y ^ 2) = (q11EdgeS000G003082Y * q11EdgeS000G003082Y) := pow_two q11EdgeS000G003082Y
  have hBridge16 : (q11EdgeS000G003082Y ^ 2) = N3.frac (37791057528379648900000000000000) (1000014412842507591043002736697977441) := hBridge15.trans hBridge14
  have hInt17 : (6250090080265672444018767104362359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000014412842507591043002736697977441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6250090080265672444018767104362359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25791066144585870497956223384982475470983329 : Int) * 1000014412842507591043002736697977441 + (37791057528379648900000000000000 : Int) * 6250090080265672444018767104362359006250000) * (6250090080265672444018767104362359006250000 : Int) = (25791302338695422870761848384982475470983329 : Int) * 6250090080265672444018767104362359006250000 * 1000014412842507591043002736697977441 := rfl
  have hBridge21 : ((q11EdgeS000G003082P01U ^ 2) + (q11EdgeS000G003082Y ^ 2)) = N3.frac (25791302338695422870761848384982475470983329) (6250090080265672444018767104362359006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G003082P01LogArgument = N3.frac (25791302338695422870761848384982475470983329) (6250090080265672444018767104362359006250000) := rfl
  have hInt23 : (6250090080265672444018767104362359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6250090080265672444018767104362359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25791302338695422870761848384982475470983329 : Int) * 6250090080265672444018767104362359006250000 = (25791302338695422870761848384982475470983329 : Int) * 6250090080265672444018767104362359006250000 := rfl
  have hBridge26 : ((q11EdgeS000G003082P01U ^ 2) + (q11EdgeS000G003082Y ^ 2)) = q11EdgeS000G003082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G003082P01AtanArgument_exact : q11EdgeS000G003082P01U / q11EdgeS000G003082Y = q11EdgeS000G003082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G003082P01U = N3.frac (5078490538002987211823) (2500018015988219322500) := rfl
  have hBridge2 : q11EdgeS000G003082Y = N3.frac (6147443170000000) (1000007206395287729) := rfl
  have hInt3 : (2500018015988219322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15368607925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6147443170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5078490538002987211823 : Int) * 1000007206395287729 * (15368607925000000000 : Int) = (5078490538002987211823 : Int) * 2500018015988219322500 * (6147443170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G003082P01U / q11EdgeS000G003082Y) = N3.frac (5078490538002987211823) (15368607925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G003082P01AtanArgument = N3.frac (5078490538002987211823) (15368607925000000000) := rfl
  have hInt10 : (15368607925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15368607925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5078490538002987211823 : Int) * 15368607925000000000 = (5078490538002987211823 : Int) * 15368607925000000000 := rfl
  have hBridge13 : (q11EdgeS000G003082P01U / q11EdgeS000G003082Y) = q11EdgeS000G003082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G003082P01LogK : Int := 2
def q11EdgeS000G003082P01LogDown : Rat := ((1134297124229 : Rat) / 1099511627776)
def q11EdgeS000G003082P01LogUp : Rat := ((567148562115 : Rat) / 549755813888)
def q11EdgeS000G003082P01LogY : Rat := ((34785496453 : Rat) / 2233808752005)
theorem q11EdgeS000G003082P01LogK_exact : logRed q11EdgeS000G003082P01LogArgument = q11EdgeS000G003082P01LogK := by
  have hBridge1 : q11EdgeS000G003082P01LogArgument = N3.frac (25791302338695422870761848384982475470983329) (6250090080265672444018767104362359006250000) := rfl
  have hInt2 : (6250090080265672444018767104362359006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (569134094671221219452368805955441121330769 : Int) * 25791302338695422870761848384982475470983329 + (-2348559671687359497487547068491710998766799 : Int) * 6250090080265672444018767104362359006250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G003082P01LogArgument.num = (25791302338695422870761848384982475470983329 : Int) ∧ q11EdgeS000G003082P01LogArgument.den = (6250090080265672444018767104362359006250000 : Nat) := N3.canonical hInt2 (569134094671221219452368805955441121330769) (-2348559671687359497487547068491710998766799) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25791302338695422870761848384982475470983329 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25791302338695422870761848384982475470983329 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25791302338695422870761848384982475470983329 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6250090080265672444018767104362359006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6250090080265672444018767104362359006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6250090080265672444018767104362359006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6250090080265672444018767104362359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25791302338695422870761848384982475470983329 : Int) * 1 * (25000360321062689776075068417449436025000000 : Int) = (25791302338695422870761848384982475470983329 : Int) * 6250090080265672444018767104362359006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G003082P01LogArgument / pow2z (2 : Int)) = N3.frac (25791302338695422870761848384982475470983329) (25000360321062689776075068417449436025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25000360321062689776075068417449436025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25000360321062689776075068417449436024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25791302338695422870761848384982475470983329 : Int) * 3 ≤ (4 : Int) * 25000360321062689776075068417449436025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22627534268164490492014728514850317687050013 rfl
  have hBridge42 : (q11EdgeS000G003082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25000360321062689776075068417449436025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25000360321062689776075068417449436024999999 rfl
  have hInt45 : (2 : Int) * 25000360321062689776075068417449436025000000 ≤ (25791302338695422870761848384982475470983329 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27373186373960889060135408320048554362949987 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G003082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G003082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G003082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25791302338695422870761848384982475470983329 : Int) - (Nat.log2 6250090080265672444018767104362359006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G003082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G003082P01LogDown_exact : rdn (q11EdgeS000G003082P01LogArgument / pow2z q11EdgeS000G003082P01LogK) = q11EdgeS000G003082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G003082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G003082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G003082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P01LogArgument = N3.frac (25791302338695422870761848384982475470983329) (6250090080265672444018767104362359006250000) := rfl
  have hInt10 : (6250090080265672444018767104362359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25791302338695422870761848384982475470983329 : Int) * 1 * (25000360321062689776075068417449436025000000 : Int) = (25791302338695422870761848384982475470983329 : Int) * 6250090080265672444018767104362359006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P01LogArgument / pow2z q11EdgeS000G003082P01LogK) = N3.frac (25791302338695422870761848384982475470983329) (25000360321062689776075068417449436025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25000360321062689776075068417449436025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1134297124229 : Int) * 25000360321062689776075068417449436025000000 ≤ (25791302338695422870761848384982475470983329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11751922682508722273280952159459374424346304 rfl
  have hInt18 : (25791302338695422870761848384982475470983329 : Int) * 1099511627776 < ((1134297124229 : Int)+1) * 25000360321062689776075068417449436025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13248437638553967502794116257990061600653695 rfl
  have hBridge19 : (rdn (q11EdgeS000G003082P01LogArgument / pow2z q11EdgeS000G003082P01LogK)) = N3.frac (1134297124229) 1099511627776 := root129_rdn_cert (1134297124229 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G003082P01LogDown = N3.frac (1134297124229) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134297124229 : Int) * 1099511627776 = (1134297124229 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G003082P01LogArgument / pow2z q11EdgeS000G003082P01LogK)) = q11EdgeS000G003082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G003082P01LogUp_exact : rup (q11EdgeS000G003082P01LogArgument / pow2z q11EdgeS000G003082P01LogK) = q11EdgeS000G003082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G003082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G003082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G003082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P01LogArgument = N3.frac (25791302338695422870761848384982475470983329) (6250090080265672444018767104362359006250000) := rfl
  have hInt10 : (6250090080265672444018767104362359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25791302338695422870761848384982475470983329 : Int) * 1 * (25000360321062689776075068417449436025000000 : Int) = (25791302338695422870761848384982475470983329 : Int) * 6250090080265672444018767104362359006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P01LogArgument / pow2z q11EdgeS000G003082P01LogK) = N3.frac (25791302338695422870761848384982475470983329) (25000360321062689776075068417449436025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25000360321062689776075068417449436025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1134297124230 : Int)-1) * 25000360321062689776075068417449436025000000 < (25791302338695422870761848384982475470983329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11751922682508722273280952159459374424346303 rfl
  have hInt18 : (25791302338695422870761848384982475470983329 : Int) * 1099511627776 ≤ (1134297124230 : Int) * 25000360321062689776075068417449436025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13248437638553967502794116257990061600653696 rfl
  have hBridge19 : (rup (q11EdgeS000G003082P01LogArgument / pow2z q11EdgeS000G003082P01LogK)) = N3.frac (1134297124230) 1099511627776 := root129_rup_cert (1134297124230 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G003082P01LogUp = N3.frac (567148562115) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134297124230 : Int) * 549755813888 = (567148562115 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G003082P01LogArgument / pow2z q11EdgeS000G003082P01LogK)) = q11EdgeS000G003082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G003082P01LogY_exact : logCoordinate q11EdgeS000G003082P01LogDown = q11EdgeS000G003082P01LogY := by
  have hBridge1 : q11EdgeS000G003082P01LogDown = N3.frac (1134297124229) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1134297124229 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (34785496453 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G003082P01LogDown - (1 : Rat)) = N3.frac (34785496453) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1134297124229 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2233808752005 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G003082P01LogDown + (1 : Rat)) = N3.frac (2233808752005) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34785496453 : Int) * 1099511627776 * (2233808752005 : Int) = (34785496453 : Int) * 1099511627776 * (2233808752005 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G003082P01LogDown - (1 : Rat)) / (q11EdgeS000G003082P01LogDown + (1 : Rat))) = N3.frac (34785496453) (2233808752005) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G003082P01LogDown = ((q11EdgeS000G003082P01LogDown - (1 : Rat)) / (q11EdgeS000G003082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G003082P01LogDown = N3.frac (34785496453) (2233808752005) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G003082P01LogY = N3.frac (34785496453) (2233808752005) := rfl
  have hInt23 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34785496453 : Int) * 2233808752005 = (34785496453 : Int) * 2233808752005 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G003082P01LogDown = q11EdgeS000G003082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G003082P01LogH0 : Rat := ((238224111224714251293522087045273096931085237844490882545166321403984832008755069239200954257022302372291662037381466079668668 : Rat) / 238204853854362402091767599395623278453986325761008438731431841901175980312864206904198921081743128492361174257443438251953125)
def q11EdgeS000G003082P01LogH1 : Rat := ((15914777485854251838700480311299793231537283095836108582257486258375389925576659339469235161379478127 : Rat) / 47737385581532770164951206748793548208173170499534046190691811912078192686750082031813262190030078125)
def q11EdgeS000G003082P01LogH2 : Rat := ((1913691298777890669890306314021117573971215130793229479120951285628319836128 : Rat) / 9566799102898291309205147844255141131716632574807757436992649924585701203125)
def q11EdgeS000G003082P01LogH3 : Rat := ((273941959358645575844039351473606694187244309450567 : Rat) / 1917232038585320350868934051924019419207128152048125)
def q11EdgeS000G003082P01LogH4 : Rat := ((6099978580305202954105684 : Rat) / 54888916945875491506720275)
def q11EdgeS000G003082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G003082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G003082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G003082P01LogP1 : Rat := ((1210030763481675581209 : Rat) / 4989901540534135591520025)
def q11EdgeS000G003082P01LogP2 : Rat := ((1464174448572046711329600830467027953901681 : Rat) / 24899117384224939621674468206805447002689976000625)
def q11EdgeS000G003082P01LogP3 : Rat := ((1771696125875995021089105317165834006583154652019045254917112329 : Rat) / 124244144193484302716949972003313521191125098374126719960943505514100015625)
def q11EdgeS000G003082P01LogP4 : Rat := ((2143806815851257059909704723961816136340827026287762969538888701716050673191014625761 : Rat) / 619966046513412599544820866867448678028222993500442158320672881975041463464286779633938470000390625)
def q11EdgeS000G003082P01LogP5 : Rat := ((2594072198141716468736646596665492318296083651265165527997180603946624183555029216047119970182849298925049 : Rat) / 3093569530576135092100877914228873746155666568324784918590023920794493250816418271483102871191469201199495769577187509765625)
def q11EdgeS000G003082P01LogP6 : Rat := ((3138907162444009594533089617252110253084931774221605076435357781915967801220675897608152218947362527860666807345768156003804241 : Rat) / 15436607366371319174444822522615641526012975514024470495756836370641345486695932821639168259634367312173586634369027456987135884783357315625244140625)
theorem q11EdgeS000G003082P01LogH6_exact : hsum (q11EdgeS000G003082P01LogY ^ 2) 6 0 = q11EdgeS000G003082P01LogH6 := by
  have hBridge1 : q11EdgeS000G003082P01LogY = N3.frac (34785496453) (2233808752005) := rfl
  have hInt2 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34785496453 : Int) * (34785496453 : Int) * (4989901540534135591520025 : Int) = (1210030763481675581209 : Int) * 2233808752005 * 2233808752005 := rfl
  have hBridge6 : (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogY) = N3.frac (1210030763481675581209) (4989901540534135591520025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P01LogY ^ 2) = (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogY) := pow_two q11EdgeS000G003082P01LogY
  have hBridge8 : (q11EdgeS000G003082P01LogY ^ 2) = N3.frac (1210030763481675581209) (4989901540534135591520025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G003082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G003082P01LogH5_exact : hsum (q11EdgeS000G003082P01LogY ^ 2) 5 1 = q11EdgeS000G003082P01LogH5 := by
  have hBridge1 : q11EdgeS000G003082P01LogY = N3.frac (34785496453) (2233808752005) := rfl
  have hInt2 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34785496453 : Int) * (34785496453 : Int) * (4989901540534135591520025 : Int) = (1210030763481675581209 : Int) * 2233808752005 * 2233808752005 := rfl
  have hBridge6 : (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogY) = N3.frac (1210030763481675581209) (4989901540534135591520025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P01LogY ^ 2) = (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogY) := pow_two q11EdgeS000G003082P01LogY
  have hBridge8 : (q11EdgeS000G003082P01LogY ^ 2) = N3.frac (1210030763481675581209) (4989901540534135591520025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1210030763481675581209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4989901540534135591520025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G003082P01LogY ^ 2) * q11EdgeS000G003082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G003082P01LogY ^ 2) * q11EdgeS000G003082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G003082P01LogY ^ 2) * q11EdgeS000G003082P01LogH6)) = q11EdgeS000G003082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P01LogY ^ 2) 5 0 q11EdgeS000G003082P01LogH6 q11EdgeS000G003082P01LogH5 q11EdgeS000G003082P01LogH6_exact hBridge32
theorem q11EdgeS000G003082P01LogH4_exact : hsum (q11EdgeS000G003082P01LogY ^ 2) 4 2 = q11EdgeS000G003082P01LogH4 := by
  have hBridge1 : q11EdgeS000G003082P01LogY = N3.frac (34785496453) (2233808752005) := rfl
  have hInt2 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34785496453 : Int) * (34785496453 : Int) * (4989901540534135591520025 : Int) = (1210030763481675581209 : Int) * 2233808752005 * 2233808752005 := rfl
  have hBridge6 : (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogY) = N3.frac (1210030763481675581209) (4989901540534135591520025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P01LogY ^ 2) = (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogY) := pow_two q11EdgeS000G003082P01LogY
  have hBridge8 : (q11EdgeS000G003082P01LogY ^ 2) = N3.frac (1210030763481675581209) (4989901540534135591520025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P01LogH4 = N3.frac (6099978580305202954105684) (54888916945875491506720275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54888916945875491506720275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1210030763481675581209 : Int) * (1 : Int) * (54888916945875491506720275 : Int) = (1210030763481675581209 : Int) * 4989901540534135591520025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G003082P01LogY ^ 2) * q11EdgeS000G003082P01LogH5) = N3.frac (1210030763481675581209) (54888916945875491506720275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54888916945875491506720275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54888916945875491506720275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54888916945875491506720275 + (1210030763481675581209 : Int) * 9) * (54888916945875491506720275 : Int) = (6099978580305202954105684 : Int) * 9 * 54888916945875491506720275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G003082P01LogY ^ 2) * q11EdgeS000G003082P01LogH5)) = N3.frac (6099978580305202954105684) (54888916945875491506720275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54888916945875491506720275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54888916945875491506720275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6099978580305202954105684 : Int) * 54888916945875491506720275 = (6099978580305202954105684 : Int) * 54888916945875491506720275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G003082P01LogY ^ 2) * q11EdgeS000G003082P01LogH5)) = q11EdgeS000G003082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P01LogY ^ 2) 4 1 q11EdgeS000G003082P01LogH5 q11EdgeS000G003082P01LogH4 q11EdgeS000G003082P01LogH5_exact hBridge32
theorem q11EdgeS000G003082P01LogH3_exact : hsum (q11EdgeS000G003082P01LogY ^ 2) 3 3 = q11EdgeS000G003082P01LogH3 := by
  have hBridge1 : q11EdgeS000G003082P01LogY = N3.frac (34785496453) (2233808752005) := rfl
  have hInt2 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34785496453 : Int) * (34785496453 : Int) * (4989901540534135591520025 : Int) = (1210030763481675581209 : Int) * 2233808752005 * 2233808752005 := rfl
  have hBridge6 : (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogY) = N3.frac (1210030763481675581209) (4989901540534135591520025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P01LogY ^ 2) = (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogY) := pow_two q11EdgeS000G003082P01LogY
  have hBridge8 : (q11EdgeS000G003082P01LogY ^ 2) = N3.frac (1210030763481675581209) (4989901540534135591520025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P01LogH3 = N3.frac (273941959358645575844039351473606694187244309450567) (1917232038585320350868934051924019419207128152048125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P01LogH4 = N3.frac (6099978580305202954105684) (54888916945875491506720275) := rfl
  have hInt19 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54888916945875491506720275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (273890291226474335838419150274859917029589736006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1210030763481675581209 : Int) * (6099978580305202954105684 : Int) * (273890291226474335838419150274859917029589736006875 : Int) = (7381161738748572231457314106682451093510491956 : Int) * 4989901540534135591520025 * 54888916945875491506720275 := rfl
  have hBridge23 : ((q11EdgeS000G003082P01LogY ^ 2) * q11EdgeS000G003082P01LogH4) = N3.frac (7381161738748572231457314106682451093510491956) (273890291226474335838419150274859917029589736006875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (273890291226474335838419150274859917029589736006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1917232038585320350868934051924019419207128152048125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 273890291226474335838419150274859917029589736006875 + (7381161738748572231457314106682451093510491956 : Int) * 7) * (1917232038585320350868934051924019419207128152048125 : Int) = (273941959358645575844039351473606694187244309450567 : Int) * 7 * 273890291226474335838419150274859917029589736006875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G003082P01LogY ^ 2) * q11EdgeS000G003082P01LogH4)) = N3.frac (273941959358645575844039351473606694187244309450567) (1917232038585320350868934051924019419207128152048125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1917232038585320350868934051924019419207128152048125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1917232038585320350868934051924019419207128152048125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (273941959358645575844039351473606694187244309450567 : Int) * 1917232038585320350868934051924019419207128152048125 = (273941959358645575844039351473606694187244309450567 : Int) * 1917232038585320350868934051924019419207128152048125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G003082P01LogY ^ 2) * q11EdgeS000G003082P01LogH4)) = q11EdgeS000G003082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P01LogY ^ 2) 3 2 q11EdgeS000G003082P01LogH4 q11EdgeS000G003082P01LogH3 q11EdgeS000G003082P01LogH4_exact hBridge32
theorem q11EdgeS000G003082P01LogH2_exact : hsum (q11EdgeS000G003082P01LogY ^ 2) 2 4 = q11EdgeS000G003082P01LogH2 := by
  have hBridge1 : q11EdgeS000G003082P01LogY = N3.frac (34785496453) (2233808752005) := rfl
  have hInt2 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34785496453 : Int) * (34785496453 : Int) * (4989901540534135591520025 : Int) = (1210030763481675581209 : Int) * 2233808752005 * 2233808752005 := rfl
  have hBridge6 : (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogY) = N3.frac (1210030763481675581209) (4989901540534135591520025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P01LogY ^ 2) = (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogY) := pow_two q11EdgeS000G003082P01LogY
  have hBridge8 : (q11EdgeS000G003082P01LogY ^ 2) = N3.frac (1210030763481675581209) (4989901540534135591520025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P01LogH2 = N3.frac (1913691298777890669890306314021117573971215130793229479120951285628319836128) (9566799102898291309205147844255141131716632574807757436992649924585701203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P01LogH3 = N3.frac (273941959358645575844039351473606694187244309450567) (1917232038585320350868934051924019419207128152048125) := rfl
  have hInt19 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1917232038585320350868934051924019419207128152048125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9566799102898291309205147844255141131716632574807757436992649924585701203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1210030763481675581209 : Int) * (273941959358645575844039351473606694187244309450567 : Int) * (9566799102898291309205147844255141131716632574807757436992649924585701203125 : Int) = (331478198232408049276745170089347627888615831677991722421300711179595503 : Int) * 4989901540534135591520025 * 1917232038585320350868934051924019419207128152048125 := rfl
  have hBridge23 : ((q11EdgeS000G003082P01LogY ^ 2) * q11EdgeS000G003082P01LogH3) = N3.frac (331478198232408049276745170089347627888615831677991722421300711179595503) (9566799102898291309205147844255141131716632574807757436992649924585701203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9566799102898291309205147844255141131716632574807757436992649924585701203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9566799102898291309205147844255141131716632574807757436992649924585701203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9566799102898291309205147844255141131716632574807757436992649924585701203125 + (331478198232408049276745170089347627888615831677991722421300711179595503 : Int) * 5) * (9566799102898291309205147844255141131716632574807757436992649924585701203125 : Int) = (1913691298777890669890306314021117573971215130793229479120951285628319836128 : Int) * 5 * 9566799102898291309205147844255141131716632574807757436992649924585701203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G003082P01LogY ^ 2) * q11EdgeS000G003082P01LogH3)) = N3.frac (1913691298777890669890306314021117573971215130793229479120951285628319836128) (9566799102898291309205147844255141131716632574807757436992649924585701203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9566799102898291309205147844255141131716632574807757436992649924585701203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9566799102898291309205147844255141131716632574807757436992649924585701203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1913691298777890669890306314021117573971215130793229479120951285628319836128 : Int) * 9566799102898291309205147844255141131716632574807757436992649924585701203125 = (1913691298777890669890306314021117573971215130793229479120951285628319836128 : Int) * 9566799102898291309205147844255141131716632574807757436992649924585701203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G003082P01LogY ^ 2) * q11EdgeS000G003082P01LogH3)) = q11EdgeS000G003082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P01LogY ^ 2) 2 3 q11EdgeS000G003082P01LogH3 q11EdgeS000G003082P01LogH2 q11EdgeS000G003082P01LogH3_exact hBridge32
theorem q11EdgeS000G003082P01LogH1_exact : hsum (q11EdgeS000G003082P01LogY ^ 2) 1 5 = q11EdgeS000G003082P01LogH1 := by
  have hBridge1 : q11EdgeS000G003082P01LogY = N3.frac (34785496453) (2233808752005) := rfl
  have hInt2 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34785496453 : Int) * (34785496453 : Int) * (4989901540534135591520025 : Int) = (1210030763481675581209 : Int) * 2233808752005 * 2233808752005 := rfl
  have hBridge6 : (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogY) = N3.frac (1210030763481675581209) (4989901540534135591520025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P01LogY ^ 2) = (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogY) := pow_two q11EdgeS000G003082P01LogY
  have hBridge8 : (q11EdgeS000G003082P01LogY ^ 2) = N3.frac (1210030763481675581209) (4989901540534135591520025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P01LogH1 = N3.frac (15914777485854251838700480311299793231537283095836108582257486258375389925576659339469235161379478127) (47737385581532770164951206748793548208173170499534046190691811912078192686750082031813262190030078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P01LogH2 = N3.frac (1913691298777890669890306314021117573971215130793229479120951285628319836128) (9566799102898291309205147844255141131716632574807757436992649924585701203125) := rfl
  have hInt19 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9566799102898291309205147844255141131716632574807757436992649924585701203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47737385581532770164951206748793548208173170499534046190691811912078192686750082031813262190030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1210030763481675581209 : Int) * (1913691298777890669890306314021117573971215130793229479120951285628319836128 : Int) * (47737385581532770164951206748793548208173170499534046190691811912078192686750082031813262190030078125 : Int) = (2315625343328450383411395035277162146226262658093185360215621015992363326631995531481098036118752 : Int) * 4989901540534135591520025 * 9566799102898291309205147844255141131716632574807757436992649924585701203125 := rfl
  have hBridge23 : ((q11EdgeS000G003082P01LogY ^ 2) * q11EdgeS000G003082P01LogH2) = N3.frac (2315625343328450383411395035277162146226262658093185360215621015992363326631995531481098036118752) (47737385581532770164951206748793548208173170499534046190691811912078192686750082031813262190030078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47737385581532770164951206748793548208173170499534046190691811912078192686750082031813262190030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47737385581532770164951206748793548208173170499534046190691811912078192686750082031813262190030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47737385581532770164951206748793548208173170499534046190691811912078192686750082031813262190030078125 + (2315625343328450383411395035277162146226262658093185360215621015992363326631995531481098036118752 : Int) * 3) * (47737385581532770164951206748793548208173170499534046190691811912078192686750082031813262190030078125 : Int) = (15914777485854251838700480311299793231537283095836108582257486258375389925576659339469235161379478127 : Int) * 3 * 47737385581532770164951206748793548208173170499534046190691811912078192686750082031813262190030078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G003082P01LogY ^ 2) * q11EdgeS000G003082P01LogH2)) = N3.frac (15914777485854251838700480311299793231537283095836108582257486258375389925576659339469235161379478127) (47737385581532770164951206748793548208173170499534046190691811912078192686750082031813262190030078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47737385581532770164951206748793548208173170499534046190691811912078192686750082031813262190030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47737385581532770164951206748793548208173170499534046190691811912078192686750082031813262190030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15914777485854251838700480311299793231537283095836108582257486258375389925576659339469235161379478127 : Int) * 47737385581532770164951206748793548208173170499534046190691811912078192686750082031813262190030078125 = (15914777485854251838700480311299793231537283095836108582257486258375389925576659339469235161379478127 : Int) * 47737385581532770164951206748793548208173170499534046190691811912078192686750082031813262190030078125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G003082P01LogY ^ 2) * q11EdgeS000G003082P01LogH2)) = q11EdgeS000G003082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P01LogY ^ 2) 1 4 q11EdgeS000G003082P01LogH2 q11EdgeS000G003082P01LogH1 q11EdgeS000G003082P01LogH2_exact hBridge32
theorem q11EdgeS000G003082P01LogH0_exact : hsum (q11EdgeS000G003082P01LogY ^ 2) 0 6 = q11EdgeS000G003082P01LogH0 := by
  have hBridge1 : q11EdgeS000G003082P01LogY = N3.frac (34785496453) (2233808752005) := rfl
  have hInt2 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34785496453 : Int) * (34785496453 : Int) * (4989901540534135591520025 : Int) = (1210030763481675581209 : Int) * 2233808752005 * 2233808752005 := rfl
  have hBridge6 : (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogY) = N3.frac (1210030763481675581209) (4989901540534135591520025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P01LogY ^ 2) = (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogY) := pow_two q11EdgeS000G003082P01LogY
  have hBridge8 : (q11EdgeS000G003082P01LogY ^ 2) = N3.frac (1210030763481675581209) (4989901540534135591520025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P01LogH0 = N3.frac (238224111224714251293522087045273096931085237844490882545166321403984832008755069239200954257022302372291662037381466079668668) (238204853854362402091767599395623278453986325761008438731431841901175980312864206904198921081743128492361174257443438251953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P01LogH1 = N3.frac (15914777485854251838700480311299793231537283095836108582257486258375389925576659339469235161379478127) (47737385581532770164951206748793548208173170499534046190691811912078192686750082031813262190030078125) := rfl
  have hInt19 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47737385581532770164951206748793548208173170499534046190691811912078192686750082031813262190030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (238204853854362402091767599395623278453986325761008438731431841901175980312864206904198921081743128492361174257443438251953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1210030763481675581209 : Int) * (15914777485854251838700480311299793231537283095836108582257486258375389925576659339469235161379478127 : Int) * (238204853854362402091767599395623278453986325761008438731431841901175980312864206904198921081743128492361174257443438251953125 : Int) = (19257370351849201754487649649818477098912083482443813734479502808851695890862335002033175279173879930487779938027827715543 : Int) * 4989901540534135591520025 * 47737385581532770164951206748793548208173170499534046190691811912078192686750082031813262190030078125 := rfl
  have hBridge23 : ((q11EdgeS000G003082P01LogY ^ 2) * q11EdgeS000G003082P01LogH1) = N3.frac (19257370351849201754487649649818477098912083482443813734479502808851695890862335002033175279173879930487779938027827715543) (238204853854362402091767599395623278453986325761008438731431841901175980312864206904198921081743128492361174257443438251953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (238204853854362402091767599395623278453986325761008438731431841901175980312864206904198921081743128492361174257443438251953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (238204853854362402091767599395623278453986325761008438731431841901175980312864206904198921081743128492361174257443438251953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 238204853854362402091767599395623278453986325761008438731431841901175980312864206904198921081743128492361174257443438251953125 + (19257370351849201754487649649818477098912083482443813734479502808851695890862335002033175279173879930487779938027827715543 : Int) * 1) * (238204853854362402091767599395623278453986325761008438731431841901175980312864206904198921081743128492361174257443438251953125 : Int) = (238224111224714251293522087045273096931085237844490882545166321403984832008755069239200954257022302372291662037381466079668668 : Int) * 1 * 238204853854362402091767599395623278453986325761008438731431841901175980312864206904198921081743128492361174257443438251953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G003082P01LogY ^ 2) * q11EdgeS000G003082P01LogH1)) = N3.frac (238224111224714251293522087045273096931085237844490882545166321403984832008755069239200954257022302372291662037381466079668668) (238204853854362402091767599395623278453986325761008438731431841901175980312864206904198921081743128492361174257443438251953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (238204853854362402091767599395623278453986325761008438731431841901175980312864206904198921081743128492361174257443438251953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (238204853854362402091767599395623278453986325761008438731431841901175980312864206904198921081743128492361174257443438251953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (238224111224714251293522087045273096931085237844490882545166321403984832008755069239200954257022302372291662037381466079668668 : Int) * 238204853854362402091767599395623278453986325761008438731431841901175980312864206904198921081743128492361174257443438251953125 = (238224111224714251293522087045273096931085237844490882545166321403984832008755069239200954257022302372291662037381466079668668 : Int) * 238204853854362402091767599395623278453986325761008438731431841901175980312864206904198921081743128492361174257443438251953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G003082P01LogY ^ 2) * q11EdgeS000G003082P01LogH1)) = q11EdgeS000G003082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P01LogY ^ 2) 0 5 q11EdgeS000G003082P01LogH1 q11EdgeS000G003082P01LogH0 q11EdgeS000G003082P01LogH1_exact hBridge32
theorem q11EdgeS000G003082P01LogP0_exact : (q11EdgeS000G003082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G003082P01LogP0 := by
  have hBridge1 : q11EdgeS000G003082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G003082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G003082P01LogP1_exact : (q11EdgeS000G003082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G003082P01LogP1 := by
  have hBridge1 : q11EdgeS000G003082P01LogP1 = N3.frac (1210030763481675581209) (4989901540534135591520025) := rfl
  have hBridge2 : q11EdgeS000G003082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G003082P01LogY = N3.frac (34785496453) (2233808752005) := rfl
  have hInt4 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34785496453 : Int) * (34785496453 : Int) * (4989901540534135591520025 : Int) = (1210030763481675581209 : Int) * 2233808752005 * 2233808752005 := rfl
  have hBridge8 : (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogY) = N3.frac (1210030763481675581209) (4989901540534135591520025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P01LogY ^ 2) = (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogY) := pow_two q11EdgeS000G003082P01LogY
  have hBridge10 : (q11EdgeS000G003082P01LogY ^ 2) = N3.frac (1210030763481675581209) (4989901540534135591520025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1210030763481675581209 : Int) * (4989901540534135591520025 : Int) = (1210030763481675581209 : Int) * 1 * 4989901540534135591520025 := rfl
  have hBridge15 : (q11EdgeS000G003082P01LogP0 * (q11EdgeS000G003082P01LogY ^ 2)) = N3.frac (1210030763481675581209) (4989901540534135591520025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1210030763481675581209 : Int) * 4989901540534135591520025 = (1210030763481675581209 : Int) * 4989901540534135591520025 := rfl
  have hBridge19 : (q11EdgeS000G003082P01LogP0 * (q11EdgeS000G003082P01LogY ^ 2)) = q11EdgeS000G003082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P01LogY ^ 2) 0 q11EdgeS000G003082P01LogP0 q11EdgeS000G003082P01LogP1 q11EdgeS000G003082P01LogP0_exact hBridge19
theorem q11EdgeS000G003082P01LogP2_exact : (q11EdgeS000G003082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G003082P01LogP2 := by
  have hBridge1 : q11EdgeS000G003082P01LogP2 = N3.frac (1464174448572046711329600830467027953901681) (24899117384224939621674468206805447002689976000625) := rfl
  have hBridge2 : q11EdgeS000G003082P01LogP1 = N3.frac (1210030763481675581209) (4989901540534135591520025) := rfl
  have hBridge3 : q11EdgeS000G003082P01LogY = N3.frac (34785496453) (2233808752005) := rfl
  have hInt4 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34785496453 : Int) * (34785496453 : Int) * (4989901540534135591520025 : Int) = (1210030763481675581209 : Int) * 2233808752005 * 2233808752005 := rfl
  have hBridge8 : (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogY) = N3.frac (1210030763481675581209) (4989901540534135591520025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P01LogY ^ 2) = (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogY) := pow_two q11EdgeS000G003082P01LogY
  have hBridge10 : (q11EdgeS000G003082P01LogY ^ 2) = N3.frac (1210030763481675581209) (4989901540534135591520025) := hBridge9.trans hBridge8
  have hInt11 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24899117384224939621674468206805447002689976000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1210030763481675581209 : Int) * (1210030763481675581209 : Int) * (24899117384224939621674468206805447002689976000625 : Int) = (1464174448572046711329600830467027953901681 : Int) * 4989901540534135591520025 * 4989901540534135591520025 := rfl
  have hBridge15 : (q11EdgeS000G003082P01LogP1 * (q11EdgeS000G003082P01LogY ^ 2)) = N3.frac (1464174448572046711329600830467027953901681) (24899117384224939621674468206805447002689976000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24899117384224939621674468206805447002689976000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24899117384224939621674468206805447002689976000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1464174448572046711329600830467027953901681 : Int) * 24899117384224939621674468206805447002689976000625 = (1464174448572046711329600830467027953901681 : Int) * 24899117384224939621674468206805447002689976000625 := rfl
  have hBridge19 : (q11EdgeS000G003082P01LogP1 * (q11EdgeS000G003082P01LogY ^ 2)) = q11EdgeS000G003082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P01LogY ^ 2) 1 q11EdgeS000G003082P01LogP1 q11EdgeS000G003082P01LogP2 q11EdgeS000G003082P01LogP1_exact hBridge19
theorem q11EdgeS000G003082P01LogP3_exact : (q11EdgeS000G003082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G003082P01LogP3 := by
  have hBridge1 : q11EdgeS000G003082P01LogP3 = N3.frac (1771696125875995021089105317165834006583154652019045254917112329) (124244144193484302716949972003313521191125098374126719960943505514100015625) := rfl
  have hBridge2 : q11EdgeS000G003082P01LogP2 = N3.frac (1464174448572046711329600830467027953901681) (24899117384224939621674468206805447002689976000625) := rfl
  have hBridge3 : q11EdgeS000G003082P01LogY = N3.frac (34785496453) (2233808752005) := rfl
  have hInt4 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34785496453 : Int) * (34785496453 : Int) * (4989901540534135591520025 : Int) = (1210030763481675581209 : Int) * 2233808752005 * 2233808752005 := rfl
  have hBridge8 : (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogY) = N3.frac (1210030763481675581209) (4989901540534135591520025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P01LogY ^ 2) = (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogY) := pow_two q11EdgeS000G003082P01LogY
  have hBridge10 : (q11EdgeS000G003082P01LogY ^ 2) = N3.frac (1210030763481675581209) (4989901540534135591520025) := hBridge9.trans hBridge8
  have hInt11 : (24899117384224939621674468206805447002689976000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (124244144193484302716949972003313521191125098374126719960943505514100015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1464174448572046711329600830467027953901681 : Int) * (1210030763481675581209 : Int) * (124244144193484302716949972003313521191125098374126719960943505514100015625 : Int) = (1771696125875995021089105317165834006583154652019045254917112329 : Int) * 24899117384224939621674468206805447002689976000625 * 4989901540534135591520025 := rfl
  have hBridge15 : (q11EdgeS000G003082P01LogP2 * (q11EdgeS000G003082P01LogY ^ 2)) = N3.frac (1771696125875995021089105317165834006583154652019045254917112329) (124244144193484302716949972003313521191125098374126719960943505514100015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (124244144193484302716949972003313521191125098374126719960943505514100015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (124244144193484302716949972003313521191125098374126719960943505514100015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1771696125875995021089105317165834006583154652019045254917112329 : Int) * 124244144193484302716949972003313521191125098374126719960943505514100015625 = (1771696125875995021089105317165834006583154652019045254917112329 : Int) * 124244144193484302716949972003313521191125098374126719960943505514100015625 := rfl
  have hBridge19 : (q11EdgeS000G003082P01LogP2 * (q11EdgeS000G003082P01LogY ^ 2)) = q11EdgeS000G003082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P01LogY ^ 2) 2 q11EdgeS000G003082P01LogP2 q11EdgeS000G003082P01LogP3 q11EdgeS000G003082P01LogP2_exact hBridge19
theorem q11EdgeS000G003082P01LogP4_exact : (q11EdgeS000G003082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G003082P01LogP4 := by
  have hBridge1 : q11EdgeS000G003082P01LogP4 = N3.frac (2143806815851257059909704723961816136340827026287762969538888701716050673191014625761) (619966046513412599544820866867448678028222993500442158320672881975041463464286779633938470000390625) := rfl
  have hBridge2 : q11EdgeS000G003082P01LogP3 = N3.frac (1771696125875995021089105317165834006583154652019045254917112329) (124244144193484302716949972003313521191125098374126719960943505514100015625) := rfl
  have hBridge3 : q11EdgeS000G003082P01LogY = N3.frac (34785496453) (2233808752005) := rfl
  have hInt4 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34785496453 : Int) * (34785496453 : Int) * (4989901540534135591520025 : Int) = (1210030763481675581209 : Int) * 2233808752005 * 2233808752005 := rfl
  have hBridge8 : (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogY) = N3.frac (1210030763481675581209) (4989901540534135591520025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P01LogY ^ 2) = (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogY) := pow_two q11EdgeS000G003082P01LogY
  have hBridge10 : (q11EdgeS000G003082P01LogY ^ 2) = N3.frac (1210030763481675581209) (4989901540534135591520025) := hBridge9.trans hBridge8
  have hInt11 : (124244144193484302716949972003313521191125098374126719960943505514100015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (619966046513412599544820866867448678028222993500442158320672881975041463464286779633938470000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1771696125875995021089105317165834006583154652019045254917112329 : Int) * (1210030763481675581209 : Int) * (619966046513412599544820866867448678028222993500442158320672881975041463464286779633938470000390625 : Int) = (2143806815851257059909704723961816136340827026287762969538888701716050673191014625761 : Int) * 124244144193484302716949972003313521191125098374126719960943505514100015625 * 4989901540534135591520025 := rfl
  have hBridge15 : (q11EdgeS000G003082P01LogP3 * (q11EdgeS000G003082P01LogY ^ 2)) = N3.frac (2143806815851257059909704723961816136340827026287762969538888701716050673191014625761) (619966046513412599544820866867448678028222993500442158320672881975041463464286779633938470000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (619966046513412599544820866867448678028222993500442158320672881975041463464286779633938470000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (619966046513412599544820866867448678028222993500442158320672881975041463464286779633938470000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2143806815851257059909704723961816136340827026287762969538888701716050673191014625761 : Int) * 619966046513412599544820866867448678028222993500442158320672881975041463464286779633938470000390625 = (2143806815851257059909704723961816136340827026287762969538888701716050673191014625761 : Int) * 619966046513412599544820866867448678028222993500442158320672881975041463464286779633938470000390625 := rfl
  have hBridge19 : (q11EdgeS000G003082P01LogP3 * (q11EdgeS000G003082P01LogY ^ 2)) = q11EdgeS000G003082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P01LogY ^ 2) 3 q11EdgeS000G003082P01LogP3 q11EdgeS000G003082P01LogP4 q11EdgeS000G003082P01LogP3_exact hBridge19
theorem q11EdgeS000G003082P01LogP5_exact : (q11EdgeS000G003082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G003082P01LogP5 := by
  have hBridge1 : q11EdgeS000G003082P01LogP5 = N3.frac (2594072198141716468736646596665492318296083651265165527997180603946624183555029216047119970182849298925049) (3093569530576135092100877914228873746155666568324784918590023920794493250816418271483102871191469201199495769577187509765625) := rfl
  have hBridge2 : q11EdgeS000G003082P01LogP4 = N3.frac (2143806815851257059909704723961816136340827026287762969538888701716050673191014625761) (619966046513412599544820866867448678028222993500442158320672881975041463464286779633938470000390625) := rfl
  have hBridge3 : q11EdgeS000G003082P01LogY = N3.frac (34785496453) (2233808752005) := rfl
  have hInt4 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34785496453 : Int) * (34785496453 : Int) * (4989901540534135591520025 : Int) = (1210030763481675581209 : Int) * 2233808752005 * 2233808752005 := rfl
  have hBridge8 : (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogY) = N3.frac (1210030763481675581209) (4989901540534135591520025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P01LogY ^ 2) = (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogY) := pow_two q11EdgeS000G003082P01LogY
  have hBridge10 : (q11EdgeS000G003082P01LogY ^ 2) = N3.frac (1210030763481675581209) (4989901540534135591520025) := hBridge9.trans hBridge8
  have hInt11 : (619966046513412599544820866867448678028222993500442158320672881975041463464286779633938470000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3093569530576135092100877914228873746155666568324784918590023920794493250816418271483102871191469201199495769577187509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2143806815851257059909704723961816136340827026287762969538888701716050673191014625761 : Int) * (1210030763481675581209 : Int) * (3093569530576135092100877914228873746155666568324784918590023920794493250816418271483102871191469201199495769577187509765625 : Int) = (2594072198141716468736646596665492318296083651265165527997180603946624183555029216047119970182849298925049 : Int) * 619966046513412599544820866867448678028222993500442158320672881975041463464286779633938470000390625 * 4989901540534135591520025 := rfl
  have hBridge15 : (q11EdgeS000G003082P01LogP4 * (q11EdgeS000G003082P01LogY ^ 2)) = N3.frac (2594072198141716468736646596665492318296083651265165527997180603946624183555029216047119970182849298925049) (3093569530576135092100877914228873746155666568324784918590023920794493250816418271483102871191469201199495769577187509765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3093569530576135092100877914228873746155666568324784918590023920794493250816418271483102871191469201199495769577187509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3093569530576135092100877914228873746155666568324784918590023920794493250816418271483102871191469201199495769577187509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2594072198141716468736646596665492318296083651265165527997180603946624183555029216047119970182849298925049 : Int) * 3093569530576135092100877914228873746155666568324784918590023920794493250816418271483102871191469201199495769577187509765625 = (2594072198141716468736646596665492318296083651265165527997180603946624183555029216047119970182849298925049 : Int) * 3093569530576135092100877914228873746155666568324784918590023920794493250816418271483102871191469201199495769577187509765625 := rfl
  have hBridge19 : (q11EdgeS000G003082P01LogP4 * (q11EdgeS000G003082P01LogY ^ 2)) = q11EdgeS000G003082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P01LogY ^ 2) 4 q11EdgeS000G003082P01LogP4 q11EdgeS000G003082P01LogP5 q11EdgeS000G003082P01LogP4_exact hBridge19
theorem q11EdgeS000G003082P01LogP6_exact : (q11EdgeS000G003082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G003082P01LogP6 := by
  have hBridge1 : q11EdgeS000G003082P01LogP6 = N3.frac (3138907162444009594533089617252110253084931774221605076435357781915967801220675897608152218947362527860666807345768156003804241) (15436607366371319174444822522615641526012975514024470495756836370641345486695932821639168259634367312173586634369027456987135884783357315625244140625) := rfl
  have hBridge2 : q11EdgeS000G003082P01LogP5 = N3.frac (2594072198141716468736646596665492318296083651265165527997180603946624183555029216047119970182849298925049) (3093569530576135092100877914228873746155666568324784918590023920794493250816418271483102871191469201199495769577187509765625) := rfl
  have hBridge3 : q11EdgeS000G003082P01LogY = N3.frac (34785496453) (2233808752005) := rfl
  have hInt4 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34785496453 : Int) * (34785496453 : Int) * (4989901540534135591520025 : Int) = (1210030763481675581209 : Int) * 2233808752005 * 2233808752005 := rfl
  have hBridge8 : (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogY) = N3.frac (1210030763481675581209) (4989901540534135591520025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P01LogY ^ 2) = (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogY) := pow_two q11EdgeS000G003082P01LogY
  have hBridge10 : (q11EdgeS000G003082P01LogY ^ 2) = N3.frac (1210030763481675581209) (4989901540534135591520025) := hBridge9.trans hBridge8
  have hInt11 : (3093569530576135092100877914228873746155666568324784918590023920794493250816418271483102871191469201199495769577187509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15436607366371319174444822522615641526012975514024470495756836370641345486695932821639168259634367312173586634369027456987135884783357315625244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2594072198141716468736646596665492318296083651265165527997180603946624183555029216047119970182849298925049 : Int) * (1210030763481675581209 : Int) * (15436607366371319174444822522615641526012975514024470495756836370641345486695932821639168259634367312173586634369027456987135884783357315625244140625 : Int) = (3138907162444009594533089617252110253084931774221605076435357781915967801220675897608152218947362527860666807345768156003804241 : Int) * 3093569530576135092100877914228873746155666568324784918590023920794493250816418271483102871191469201199495769577187509765625 * 4989901540534135591520025 := rfl
  have hBridge15 : (q11EdgeS000G003082P01LogP5 * (q11EdgeS000G003082P01LogY ^ 2)) = N3.frac (3138907162444009594533089617252110253084931774221605076435357781915967801220675897608152218947362527860666807345768156003804241) (15436607366371319174444822522615641526012975514024470495756836370641345486695932821639168259634367312173586634369027456987135884783357315625244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15436607366371319174444822522615641526012975514024470495756836370641345486695932821639168259634367312173586634369027456987135884783357315625244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15436607366371319174444822522615641526012975514024470495756836370641345486695932821639168259634367312173586634369027456987135884783357315625244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3138907162444009594533089617252110253084931774221605076435357781915967801220675897608152218947362527860666807345768156003804241 : Int) * 15436607366371319174444822522615641526012975514024470495756836370641345486695932821639168259634367312173586634369027456987135884783357315625244140625 = (3138907162444009594533089617252110253084931774221605076435357781915967801220675897608152218947362527860666807345768156003804241 : Int) * 15436607366371319174444822522615641526012975514024470495756836370641345486695932821639168259634367312173586634369027456987135884783357315625244140625 := rfl
  have hBridge19 : (q11EdgeS000G003082P01LogP5 * (q11EdgeS000G003082P01LogY ^ 2)) = q11EdgeS000G003082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P01LogY ^ 2) 5 q11EdgeS000G003082P01LogP5 q11EdgeS000G003082P01LogP6 q11EdgeS000G003082P01LogP5_exact hBridge19
def q11EdgeS000G003082P01LogPositive : QI := ⟨((779246672457 : Rat) / 549755813888), ((389623336229 : Rat) / 274877906944)⟩
theorem q11EdgeS000G003082P01LogPositive_exact : logPos q11EdgeS000G003082P01LogArgument q11EdgeS000G003082P01LogK = q11EdgeS000G003082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G003082P01LogArgument q11EdgeS000G003082P01LogK q11EdgeS000G003082P01LogDown q11EdgeS000G003082P01LogUp q11EdgeS000G003082P01LogY q11EdgeS000G003082P01LogH0 q11EdgeS000G003082P01LogP6 q11EdgeS000G003082P01LogPositive
    q11EdgeS000G003082P01LogDown_exact q11EdgeS000G003082P01LogUp_exact q11EdgeS000G003082P01LogY_exact q11EdgeS000G003082P01LogH0_exact q11EdgeS000G003082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P01LogDown = N3.frac (1134297124229) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G003082P01LogUp = N3.frac (567148562115) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G003082P01LogY = N3.frac (34785496453) (2233808752005) := rfl
  have hBridge7 : q11EdgeS000G003082P01LogH0 = N3.frac (238224111224714251293522087045273096931085237844490882545166321403984832008755069239200954257022302372291662037381466079668668) (238204853854362402091767599395623278453986325761008438731431841901175980312864206904198921081743128492361174257443438251953125) := rfl
  have hBridge8 : q11EdgeS000G003082P01LogP6 = N3.frac (3138907162444009594533089617252110253084931774221605076435357781915967801220675897608152218947362527860666807345768156003804241) (15436607366371319174444822522615641526012975514024470495756836370641345486695932821639168259634367312173586634369027456987135884783357315625244140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1134297124229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134297124228 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G003082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2233808752005 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2233808752004 rfl
  have hInt15 : (0 : Int) * 2233808752005 ≤ (34785496453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34785496453 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G003082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (238204853854362402091767599395623278453986325761008438731431841901175980312864206904198921081743128492361174257443438251953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (532104087309946691441605382690432027902425800165533642412933268123984383124561643471702696495876102447505671843736059383471688910009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34785496453 : Int) * (238224111224714251293522087045273096931085237844490882545166321403984832008755069239200954257022302372291662037381466079668668 : Int) * (532104087309946691441605382690432027902425800165533642412933268123984383124561643471702696495876102447505671843736059383471688910009765625 : Int) = (8286743976026375074309363220790504563712590726480198960365722685493372353906350325965994202861864549513245095282807741722254266129234604 : Int) * 2233808752005 * 238204853854362402091767599395623278453986325761008438731431841901175980312864206904198921081743128492361174257443438251953125 := rfl
  have hBridge21 : (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogH0) = N3.frac (8286743976026375074309363220790504563712590726480198960365722685493372353906350325965994202861864549513245095282807741722254266129234604) (532104087309946691441605382690432027902425800165533642412933268123984383124561643471702696495876102447505671843736059383471688910009765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (532104087309946691441605382690432027902425800165533642412933268123984383124561643471702696495876102447505671843736059383471688910009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (532104087309946691441605382690432027902425800165533642412933268123984383124561643471702696495876102447505671843736059383471688910009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (8286743976026375074309363220790504563712590726480198960365722685493372353906350325965994202861864549513245095282807741722254266129234604 : Int) * (532104087309946691441605382690432027902425800165533642412933268123984383124561643471702696495876102447505671843736059383471688910009765625 : Int) = (16573487952052750148618726441581009127425181452960397920731445370986744707812700651931988405723729099026490190565615483444508532258469208 : Int) * 1 * 532104087309946691441605382690432027902425800165533642412933268123984383124561643471702696495876102447505671843736059383471688910009765625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogH0)) = N3.frac (16573487952052750148618726441581009127425181452960397920731445370986744707812700651931988405723729099026490190565615483444508532258469208) (532104087309946691441605382690432027902425800165533642412933268123984383124561643471702696495876102447505671843736059383471688910009765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15436607366371319174444822522615641526012975514024470495756836370641345486695932821639168259634367312173586634369027456987135884783357315625244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34482428636265106290492115887977762085515498576419625813157522301049337583090281027215108708480053863214245803644625464318012828127262875010813500042969970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34785496453 : Int) * (3138907162444009594533089617252110253084931774221605076435357781915967801220675897608152218947362527860666807345768156003804241 : Int) * (34482428636265106290492115887977762085515498576419625813157522301049337583090281027215108708480053863214245803644625464318012828127262875010813500042969970703125 : Int) = (109188443965492390561728757072054408815450826539932640222308932006623845493424030506510970196077558606602338905141052535230683079811857173 : Int) * 2233808752005 * 15436607366371319174444822522615641526012975514024470495756836370641345486695932821639168259634367312173586634369027456987135884783357315625244140625 := rfl
  have hBridge31 : (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogP6) = N3.frac (109188443965492390561728757072054408815450826539932640222308932006623845493424030506510970196077558606602338905141052535230683079811857173) (34482428636265106290492115887977762085515498576419625813157522301049337583090281027215108708480053863214245803644625464318012828127262875010813500042969970703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2233808752005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (34785496453 : Int) * (34785496453 : Int) * (4989901540534135591520025 : Int) = (1210030763481675581209 : Int) * 2233808752005 * 2233808752005 := rfl
  have hBridge36 : (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogY) = N3.frac (1210030763481675581209) (4989901540534135591520025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G003082P01LogY ^ 2) = (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogY) := pow_two q11EdgeS000G003082P01LogY
  have hBridge38 : (q11EdgeS000G003082P01LogY ^ 2) = N3.frac (1210030763481675581209) (4989901540534135591520025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4989901540534135591520025 - (1210030763481675581209 : Int) * 1) * (4989901540534135591520025 : Int) = (4988691509770653915938816 : Int) * 1 * 4989901540534135591520025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G003082P01LogY ^ 2)) = N3.frac (4988691509770653915938816) (4989901540534135591520025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (34482428636265106290492115887977762085515498576419625813157522301049337583090281027215108708480053863214245803644625464318012828127262875010813500042969970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4989901540534135591520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34474066788018101420907010506353232834628305767384711583909901247684207183001781680977381942975993564208044178906106509998479696304532968270546023219200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4988691509770653915938816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (109188443965492390561728757072054408815450826539932640222308932006623845493424030506510970196077558606602338905141052535230683079811857173 : Int) * 4989901540534135591520025 * (34474066788018101420907010506353232834628305767384711583909901247684207183001781680977381942975993564208044178906106509998479696304532968270546023219200000000000 : Int) = (109188443965492390561728757072054408815450826539932640222308932006623845493424030506510970196077558606602338905141052535230683079811857173 : Int) * 34482428636265106290492115887977762085515498576419625813157522301049337583090281027215108708480053863214245803644625464318012828127262875010813500042969970703125 * (4988691509770653915938816 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogP6) / ((1 : Rat) - (q11EdgeS000G003082P01LogY ^ 2))) = N3.frac (109188443965492390561728757072054408815450826539932640222308932006623845493424030506510970196077558606602338905141052535230683079811857173) (34474066788018101420907010506353232834628305767384711583909901247684207183001781680977381942975993564208044178906106509998479696304532968270546023219200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34474066788018101420907010506353232834628305767384711583909901247684207183001781680977381942975993564208044178906106509998479696304532968270546023219200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17237033394009050710453505253176616417314152883692355791954950623842103591500890840488690971487996782104022089453053254999239848152266484135273011609600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (109188443965492390561728757072054408815450826539932640222308932006623845493424030506510970196077558606602338905141052535230683079811857173 : Int) * (17237033394009050710453505253176616417314152883692355791954950623842103591500890840488690971487996782104022089453053254999239848152266484135273011609600000000000 : Int) = (109188443965492390561728757072054408815450826539932640222308932006623845493424030506510970196077558606602338905141052535230683079811857173 : Int) * 1 * 34474066788018101420907010506353232834628305767384711583909901247684207183001781680977381942975993564208044178906106509998479696304532968270546023219200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogP6) / ((1 : Rat) - (q11EdgeS000G003082P01LogY ^ 2)))) = N3.frac (109188443965492390561728757072054408815450826539932640222308932006623845493424030506510970196077558606602338905141052535230683079811857173) (17237033394009050710453505253176616417314152883692355791954950623842103591500890840488690971487996782104022089453053254999239848152266484135273011609600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G003082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G003082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G003082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G003082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((567148562115 : Int) * 1099511627776 - (1134297124229 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G003082P01LogUp - q11EdgeS000G003082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1134297124229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1134297124229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1134297124229 : Int) = (1 : Int) * 1099511627776 * (1134297124229 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G003082P01LogUp - q11EdgeS000G003082P01LogDown) / q11EdgeS000G003082P01LogDown) = N3.frac (1) (1134297124229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (532104087309946691441605382690432027902425800165533642412933268123984383124561643471702696495876102447505671843736059383471688910009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (17237033394009050710453505253176616417314152883692355791954950623842103591500890840488690971487996782104022089453053254999239848152266484135273011609600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (442417190446232301568306634831533154711063257348103798660177066011947325515189531572543068268191917407336566962628366878313822769241506426138673964646400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((16573487952052750148618726441581009127425181452960397920731445370986744707812700651931988405723729099026490190565615483444508532258469208 : Int) * 17237033394009050710453505253176616417314152883692355791954950623842103591500890840488690971487996782104022089453053254999239848152266484135273011609600000000000 - (109188443965492390561728757072054408815450826539932640222308932006623845493424030506510970196077558606602338905141052535230683079811857173 : Int) * 532104087309946691441605382690432027902425800165533642412933268123984383124561643471702696495876102447505671843736059383471688910009765625) * (442417190446232301568306634831533154711063257348103798660177066011947325515189531572543068268191917407336566962628366878313822769241506426138673964646400000000000 : Int) = (13780003105615296196251692251813747833255842879209831710456459218793965936988440828118755916109792434880241826001399622915545679801943876756410359346437553662181 : Int) * 532104087309946691441605382690432027902425800165533642412933268123984383124561643471702696495876102447505671843736059383471688910009765625 * 17237033394009050710453505253176616417314152883692355791954950623842103591500890840488690971487996782104022089453053254999239848152266484135273011609600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogP6) / ((1 : Rat) - (q11EdgeS000G003082P01LogY ^ 2))))) = N3.frac (13780003105615296196251692251813747833255842879209831710456459218793965936988440828118755916109792434880241826001399622915545679801943876756410359346437553662181) (442417190446232301568306634831533154711063257348103798660177066011947325515189531572543068268191917407336566962628366878313822769241506426138673964646400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G003082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (442417190446232301568306634831533154711063257348103798660177066011947325515189531572543068268191917407336566962628366878313822769241506426138673964646400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4320480375451487320002994480776690963975227122540076158790791660272923100734272769263115901056561693431021161744417645296033425480874086192760487936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((13780003105615296196251692251813747833255842879209831710456459218793965936988440828118755916109792434880241826001399622915545679801943876756410359346437553662181 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 442417190446232301568306634831533154711063257348103798660177066011947325515189531572543068268191917407336566962628366878313822769241506426138673964646400000000000) * (4320480375451487320002994480776690963975227122540076158790791660272923100734272769263115901056561693431021161744417645296033425480874086192760487936000000000000000000000 : Int) = (6124027924645819143572705660902331409816054590922613068606672297563633500428847085808535006767314968947649436441744142869411777630455873717951961589662193040373067714749 : Int) * 442417190446232301568306634831533154711063257348103798660177066011947325515189531572543068268191917407336566962628366878313822769241506426138673964646400000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogP6) / ((1 : Rat) - (q11EdgeS000G003082P01LogY ^ 2))))) + ((q11EdgeS000G003082P01LogK : Rat) * L2.lo)) = N3.frac (6124027924645819143572705660902331409816054590922613068606672297563633500428847085808535006767314968947649436441744142869411777630455873717951961589662193040373067714749) (4320480375451487320002994480776690963975227122540076158790791660272923100734272769263115901056561693431021161744417645296033425480874086192760487936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (532104087309946691441605382690432027902425800165533642412933268123984383124561643471702696495876102447505671843736059383471688910009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17237033394009050710453505253176616417314152883692355791954950623842103591500890840488690971487996782104022089453053254999239848152266484135273011609600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (265450314267739380940983980898919892826637954408862279196106239607168395309113718943525840960915150444401940177577020126988293661544903855683204378787840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((16573487952052750148618726441581009127425181452960397920731445370986744707812700651931988405723729099026490190565615483444508532258469208 : Int) * 17237033394009050710453505253176616417314152883692355791954950623842103591500890840488690971487996782104022089453053254999239848152266484135273011609600000000000 + (109188443965492390561728757072054408815450826539932640222308932006623845493424030506510970196077558606602338905141052535230683079811857173 : Int) * 532104087309946691441605382690432027902425800165533642412933268123984383124561643471702696495876102447505671843736059383471688910009765625) * (265450314267739380940983980898919892826637954408862279196106239607168395309113718943525840960915150444401940177577020126988293661544903855683204378787840000000000 : Int) = (8268001863369177717754378355162385865582806973243718302065391416733809487511911611977057564107072921067745633482878962554410759919444670471931320646720737398237 : Int) * 532104087309946691441605382690432027902425800165533642412933268123984383124561643471702696495876102447505671843736059383471688910009765625 * 17237033394009050710453505253176616417314152883692355791954950623842103591500890840488690971487996782104022089453053254999239848152266484135273011609600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogP6) / ((1 : Rat) - (q11EdgeS000G003082P01LogY ^ 2))))) = N3.frac (8268001863369177717754378355162385865582806973243718302065391416733809487511911611977057564107072921067745633482878962554410759919444670471931320646720737398237) (265450314267739380940983980898919892826637954408862279196106239607168395309113718943525840960915150444401940177577020126988293661544903855683204378787840000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (265450314267739380940983980898919892826637954408862279196106239607168395309113718943525840960915150444401940177577020126988293661544903855683204378787840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1134297124229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (265450314267739380940983980898919892826637954408862279196106239607168395309113718943525840960915150444401940177577020126988293661544903855683204378787840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((8268001863369177717754378355162385865582806973243718302065391416733809487511911611977057564107072921067745633482878962554410759919444670471931320646720737398237 : Int) * 1134297124229 + (1 : Int) * 265450314267739380940983980898919892826637954408862279196106239607168395309113718943525840960915150444401940177577020126988293661544903855683204378787840000000000) * (265450314267739380940983980898919892826637954408862279196106239607168395309113718943525840960915150444401940177577020126988293661544903855683204378787840000000000 : Int) = (8268001863603199570228147279859483922531847106563590639041017490902263315507857821127493563139083159315149323352189162090370250224256172737314010479680737398237 : Int) * 265450314267739380940983980898919892826637954408862279196106239607168395309113718943525840960915150444401940177577020126988293661544903855683204378787840000000000 * 1134297124229 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogP6) / ((1 : Rat) - (q11EdgeS000G003082P01LogY ^ 2))))) + ((q11EdgeS000G003082P01LogUp - q11EdgeS000G003082P01LogDown) / q11EdgeS000G003082P01LogDown)) = N3.frac (8268001863603199570228147279859483922531847106563590639041017490902263315507857821127493563139083159315149323352189162090370250224256172737314010479680737398237) (265450314267739380940983980898919892826637954408862279196106239607168395309113718943525840960915150444401940177577020126988293661544903855683204378787840000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G003082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (265450314267739380940983980898919892826637954408862279196106239607168395309113718943525840960915150444401940177577020126988293661544903855683204378787840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (12961441126354461960008983442330072891925681367620228476372374980818769302202818307789347703169685080293063485233252935888100276442622258578281463808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((8268001863603199570228147279859483922531847106563590639041017490902263315507857821127493563139083159315149323352189162090370250224256172737314010479680737398237 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 265450314267739380940983980898919892826637954408862279196106239607168395309113718943525840960915150444401940177577020126988293661544903855683204378787840000000000) * (12961441126354461960008983442330072891925681367620228476372374980818769302202818307789347703169685080293063485233252935888100276442622258578281463808000000000000000000000 : Int) = (18372083773948884279009524822419236123220639814800824137383513858923498563381609900173191778314222013106329945539743155621411442398117810945723286243347321939102348103113 : Int) * 265450314267739380940983980898919892826637954408862279196106239607168395309113718943525840960915150444401940177577020126988293661544903855683204378787840000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogP6) / ((1 : Rat) - (q11EdgeS000G003082P01LogY ^ 2))))) + ((q11EdgeS000G003082P01LogUp - q11EdgeS000G003082P01LogDown) / q11EdgeS000G003082P01LogDown)) + ((q11EdgeS000G003082P01LogK : Rat) * L2.hi)) = N3.frac (18372083773948884279009524822419236123220639814800824137383513858923498563381609900173191778314222013106329945539743155621411442398117810945723286243347321939102348103113) (12961441126354461960008983442330072891925681367620228476372374980818769302202818307789347703169685080293063485233252935888100276442622258578281463808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4320480375451487320002994480776690963975227122540076158790791660272923100734272769263115901056561693431021161744417645296033425480874086192760487936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1558493344914 : Int) * 4320480375451487320002994480776690963975227122540076158790791660272923100734272769263115901056561693431021161744417645296033425480874086192760487936000000000000000000000 ≤ (6124027924645819143572705660902331409816054590922613068606672297563633500428847085808535006767314968947649436441744142869411777630455873717951961589662193040373067714749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 320628534803480581306516230032335563061431980967122027953055589949115736197046760907756877208534093295484738442116008051468381547222185790322486282530169354345433268224 rfl
  have hInt114 : (6124027924645819143572705660902331409816054590922613068606672297563633500428847085808535006767314968947649436441744142869411777630455873717951961589662193040373067714749 : Int) * 1099511627776 < ((1558493344914 : Int)+1) * 4320480375451487320002994480776690963975227122540076158790791660272923100734272769263115901056561693431021161744417645296033425480874086192760487936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3999851840648006738696478250744355400913795141572954130837736070323807364537226008355359023848027600135536423302301637244565043933651900402438001653469830645654566731775 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogP6) / ((1 : Rat) - (q11EdgeS000G003082P01LogY ^ 2))))) + ((q11EdgeS000G003082P01LogK : Rat) * L2.lo))) = N3.frac (1558493344914) 1099511627776 := root129_rdn_cert (1558493344914 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (12961441126354461960008983442330072891925681367620228476372374980818769302202818307789347703169685080293063485233252935888100276442622258578281463808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1558493344916 : Int)-1) * 12961441126354461960008983442330072891925681367620228476372374980818769302202818307789347703169685080293063485233252935888100276442622258578281463808000000000000000000000 < (18372083773948884279009524822419236123220639814800824137383513858923498563381609900173191778314222013106329945539743155621411442398117810945723286243347321939102348103113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 564397043291218020605345303802944158907672962741647652728393276720626156242455372795334228485585016116350899763533851788034506052109540618368659872739507117560522866687 rfl
  have hInt118 : (18372083773948884279009524822419236123220639814800824137383513858923498563381609900173191778314222013106329945539743155621411442398117810945723286243347321939102348103113 : Int) * 1099511627776 ≤ (1558493344916 : Int) * 12961441126354461960008983442330072891925681367620228476372374980818769302202818307789347703169685080293063485233252935888100276442622258578281463808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12397044083063243939403638138527128733018008404878580823643981704098143145960362934994013474684100064176712585469719084100065770390512717959912803935260492882439477133312 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogP6) / ((1 : Rat) - (q11EdgeS000G003082P01LogY ^ 2))))) + ((q11EdgeS000G003082P01LogUp - q11EdgeS000G003082P01LogDown) / q11EdgeS000G003082P01LogDown)) + ((q11EdgeS000G003082P01LogK : Rat) * L2.hi))) = N3.frac (1558493344916) 1099511627776 := root129_rup_cert (1558493344916 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G003082P01LogPositive.lo = N3.frac (779246672457) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G003082P01LogPositive.hi = N3.frac (389623336229) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1558493344914 : Int) * 549755813888 = (779246672457 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogP6) / ((1 : Rat) - (q11EdgeS000G003082P01LogY ^ 2))))) + ((q11EdgeS000G003082P01LogK : Rat) * L2.lo))) = q11EdgeS000G003082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1558493344916 : Int) * 274877906944 = (389623336229 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G003082P01LogY * q11EdgeS000G003082P01LogP6) / ((1 : Rat) - (q11EdgeS000G003082P01LogY ^ 2))))) + ((q11EdgeS000G003082P01LogUp - q11EdgeS000G003082P01LogDown) / q11EdgeS000G003082P01LogDown)) + ((q11EdgeS000G003082P01LogK : Rat) * L2.hi))) = q11EdgeS000G003082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G003082P01LogValue : QI := ⟨((779246672457 : Rat) / 549755813888), ((389623336229 : Rat) / 274877906944)⟩
theorem q11EdgeS000G003082P01LogValue_exact : logI q11EdgeS000G003082P01LogArgument = q11EdgeS000G003082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G003082P01LogArgument q11EdgeS000G003082P01LogK q11EdgeS000G003082P01LogPositive q11EdgeS000G003082P01LogValue q11EdgeS000G003082P01LogK_exact q11EdgeS000G003082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P01LogArgument = N3.frac (25791302338695422870761848384982475470983329) (6250090080265672444018767104362359006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6250090080265672444018767104362359006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250090080265672444018767104362359006249999 rfl
  have hInt7 : (0 : Int) * 6250090080265672444018767104362359006250000 < (25791302338695422870761848384982475470983329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25791302338695422870761848384982475470983328 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G003082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G003082P01LogPositive.lo = N3.frac (779246672457) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G003082P01LogPositive.hi = N3.frac (389623336229) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G003082P01LogValue.lo = N3.frac (779246672457) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G003082P01LogValue.hi = N3.frac (389623336229) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (779246672457 : Int) * 549755813888 = (779246672457 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G003082P01LogPositive.lo = q11EdgeS000G003082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (389623336229 : Int) * 274877906944 = (389623336229 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G003082P01LogPositive.hi = q11EdgeS000G003082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G003082P01AtanMagnitude : Rat := ((5078490538002987211823 : Rat) / 15368607925000000000)
def q11EdgeS000G003082P01AtanReduced : Rat := ((15368607925000000000 : Rat) / 5078490538002987211823)
def q11EdgeS000G003082P01AtanRatio : Rat := ((15368607925000000000 : Rat) / 5078490538002987211823)
def q11EdgeS000G003082P01AtanDown : Rat := ((3327359377 : Rat) / 1099511627776)
def q11EdgeS000G003082P01AtanUp : Rat := ((1663679689 : Rat) / 549755813888)
def q11EdgeS000G003082P01AtanIndex : Nat := 0
theorem q11EdgeS000G003082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G003082P01AtanArgument = q11EdgeS000G003082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G003082P01AtanArgument = N3.frac (5078490538002987211823) (15368607925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15368607925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15368607924999999999 rfl
  have hInt5 : (0 : Int) * 15368607925000000000 ≤ (5078490538002987211823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5078490538002987211823 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G003082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G003082P01AtanMagnitude = N3.frac (5078490538002987211823) (15368607925000000000) := rfl
  have hInt8 : (15368607925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15368607925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5078490538002987211823 : Int) * 15368607925000000000 = (5078490538002987211823 : Int) * 15368607925000000000 := rfl
  have hBridge11 : q11EdgeS000G003082P01AtanArgument = q11EdgeS000G003082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G003082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G003082P01AtanMagnitude = q11EdgeS000G003082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G003082P01AtanMagnitude = N3.frac (5078490538002987211823) (15368607925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15368607925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15368607924999999999 rfl
  have hInt5 : (1 : Int) * 15368607925000000000 < (5078490538002987211823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5063121930077987211822 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G003082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (15368607925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5078490538002987211823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5078490538002987211823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 15368607925000000000 * (5078490538002987211823 : Int) = (15368607925000000000 : Int) * 1 * (5078490538002987211823 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G003082P01AtanMagnitude) = N3.frac (15368607925000000000) (5078490538002987211823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G003082P01AtanReduced = N3.frac (15368607925000000000) (5078490538002987211823) := rfl
  have hInt14 : (5078490538002987211823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5078490538002987211823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (15368607925000000000 : Int) * 5078490538002987211823 = (15368607925000000000 : Int) * 5078490538002987211823 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G003082P01AtanMagnitude) = q11EdgeS000G003082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G003082P01AtanIndex_exact : atIdx q11EdgeS000G003082P01AtanReduced = q11EdgeS000G003082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G003082P01AtanReduced = N3.frac (15368607925000000000) (5078490538002987211823) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5078490538002987211823 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5078490538002987211822 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (15368607925000000000 : Int) * 8 < (1 : Int) * 5078490538002987211823 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4955541674602987211822 rfl
  have hBridge13 : q11EdgeS000G003082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G003082P01AtanIndex]
theorem q11EdgeS000G003082P01AtanRatio_exact : (q11EdgeS000G003082P01AtanReduced - (q11EdgeS000G003082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G003082P01AtanReduced * ((q11EdgeS000G003082P01AtanIndex : Rat) / 4)) = q11EdgeS000G003082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G003082P01AtanReduced = N3.frac (15368607925000000000) (5078490538002987211823) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G003082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G003082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G003082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G003082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5078490538002987211823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5078490538002987211823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((15368607925000000000 : Int) * 1 - (0 : Int) * 5078490538002987211823) * (5078490538002987211823 : Int) = (15368607925000000000 : Int) * 5078490538002987211823 * 1 := rfl
  have hBridge16 : (q11EdgeS000G003082P01AtanReduced - ((q11EdgeS000G003082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (15368607925000000000) (5078490538002987211823) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5078490538002987211823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15368607925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5078490538002987211823 * 1 := rfl
  have hBridge22 : (q11EdgeS000G003082P01AtanReduced * ((q11EdgeS000G003082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G003082P01AtanReduced * ((q11EdgeS000G003082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5078490538002987211823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5078490538002987211823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (15368607925000000000 : Int) * 1 * (5078490538002987211823 : Int) = (15368607925000000000 : Int) * 5078490538002987211823 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G003082P01AtanReduced - ((q11EdgeS000G003082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G003082P01AtanReduced * ((q11EdgeS000G003082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (15368607925000000000) (5078490538002987211823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G003082P01AtanRatio = N3.frac (15368607925000000000) (5078490538002987211823) := rfl
  have hInt35 : (5078490538002987211823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5078490538002987211823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (15368607925000000000 : Int) * 5078490538002987211823 = (15368607925000000000 : Int) * 5078490538002987211823 := rfl
  have hBridge38 : ((q11EdgeS000G003082P01AtanReduced - ((q11EdgeS000G003082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G003082P01AtanReduced * ((q11EdgeS000G003082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G003082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G003082P01AtanDown_exact : rdn q11EdgeS000G003082P01AtanRatio = q11EdgeS000G003082P01AtanDown := by
  have hBridge1 : q11EdgeS000G003082P01AtanRatio = N3.frac (15368607925000000000) (5078490538002987211823) := rfl
  have hInt2 : 0 < (5078490538002987211823 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (3327359377 : Int) * 5078490538002987211823 ≤ (15368607925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3637869371529655685729 rfl
  have hInt4 : (15368607925000000000 : Int) * 1099511627776 < ((3327359377 : Int)+1) * 5078490538002987211823 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1440621166473331526093 rfl
  have hBridge5 : (rdn q11EdgeS000G003082P01AtanRatio) = N3.frac (3327359377) 1099511627776 := root129_rdn_cert (3327359377 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G003082P01AtanDown = N3.frac (3327359377) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3327359377 : Int) * 1099511627776 = (3327359377 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G003082P01AtanRatio) = q11EdgeS000G003082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G003082P01AtanUp_exact : rup q11EdgeS000G003082P01AtanRatio = q11EdgeS000G003082P01AtanUp := by
  have hBridge1 : q11EdgeS000G003082P01AtanRatio = N3.frac (15368607925000000000) (5078490538002987211823) := rfl
  have hInt2 : 0 < (5078490538002987211823 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((3327359378 : Int)-1) * 5078490538002987211823 < (15368607925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3637869371529655685728 rfl
  have hInt4 : (15368607925000000000 : Int) * 1099511627776 ≤ (3327359378 : Int) * 5078490538002987211823 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1440621166473331526094 rfl
  have hBridge5 : (rup q11EdgeS000G003082P01AtanRatio) = N3.frac (3327359378) 1099511627776 := root129_rup_cert (3327359378 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G003082P01AtanUp = N3.frac (1663679689) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3327359378 : Int) * 549755813888 = (1663679689 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G003082P01AtanRatio) = q11EdgeS000G003082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G003082P01AtanH0 : Rat := ((8947468514053805735706181618388202470722794495829161529566804548259667615990796457472052548358502407996668127319135020500453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G003082P01AtanH1 : Rat := ((2467051470575640212306336298039891006304576710883375951163077722059766883593759511538187378232547003 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G003082P01AtanH2 : Rat := ((1224417006475771682301540054036495566851967898469232025586050366280782389413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G003082P01AtanH3 : Rat := ((144687631504287515847166065400496588764738977612799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G003082P01AtanH4 : Rat := ((13298084373877107533314775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G003082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G003082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G003082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G003082P01AtanP1 : Rat := ((11071320423709828129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G003082P01AtanP2 : Rat := ((122574135924454368252339013106719640641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G003082P01AtanP3 : Rat := ((1357057534478996201930730862890524637511173390986753390689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G003082P01AtanP4 : Rat := ((15024418797626614925619711497450875108470262489598766361518336364544178890881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G003082P01AtanP5 : Rat := ((166340154688533400838801867546351900005384500336923765569014132968866239141213360202618355391649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G003082P01AtanP6 : Rat := ((1841605151886211965404404688687880449916600018504251636538048852443334338939164993592578062384663385456238271894721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G003082P01AtanH6_exact : hsum (-q11EdgeS000G003082P01AtanDown ^ 2) 6 0 = q11EdgeS000G003082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G003082P01AtanDown = N3.frac (3327359377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3327359377 : Int) * (3327359377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11071320423709828129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanDown) = N3.frac (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P01AtanDown ^ 2) = (q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanDown) := pow_two q11EdgeS000G003082P01AtanDown
  have hBridge8 : (q11EdgeS000G003082P01AtanDown ^ 2) = N3.frac (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P01AtanDown ^ 2)) = N3.frac (-11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G003082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G003082P01AtanH5_exact : hsum (-q11EdgeS000G003082P01AtanDown ^ 2) 5 1 = q11EdgeS000G003082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G003082P01AtanDown = N3.frac (3327359377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3327359377 : Int) * (3327359377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11071320423709828129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanDown) = N3.frac (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P01AtanDown ^ 2) = (q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanDown) := pow_two q11EdgeS000G003082P01AtanDown
  have hBridge8 : (q11EdgeS000G003082P01AtanDown ^ 2) = N3.frac (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P01AtanDown ^ 2)) = N3.frac (-11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11071320423709828129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P01AtanDown ^ 2)) * q11EdgeS000G003082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G003082P01AtanDown ^ 2)) * q11EdgeS000G003082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G003082P01AtanDown ^ 2)) * q11EdgeS000G003082P01AtanH6)) = q11EdgeS000G003082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P01AtanDown ^ 2) 5 0 q11EdgeS000G003082P01AtanH6 q11EdgeS000G003082P01AtanH5 q11EdgeS000G003082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e16a200b6b5d6788 : q11EdgeS000G003082P01AtanH4 = N3.frac (13298084373877107533314775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G003082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P01AtanH4_exact : hsum (-q11EdgeS000G003082P01AtanDown ^ 2) 4 2 = q11EdgeS000G003082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G003082P01AtanDown = N3.frac (3327359377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3327359377 : Int) * (3327359377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11071320423709828129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanDown) = N3.frac (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P01AtanDown ^ 2) = (q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanDown) := pow_two q11EdgeS000G003082P01AtanDown
  have hBridge8 : (q11EdgeS000G003082P01AtanDown ^ 2) = N3.frac (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P01AtanDown ^ 2)) = N3.frac (-11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P01AtanH4 = N3.frac (13298084373877107533314775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e16a200b6b5d6788
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11071320423709828129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11071320423709828129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P01AtanDown ^ 2)) * q11EdgeS000G003082P01AtanH5) = N3.frac (-11071320423709828129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11071320423709828129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298084373877107533314775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G003082P01AtanDown ^ 2)) * q11EdgeS000G003082P01AtanH5)) = N3.frac (13298084373877107533314775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298084373877107533314775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298084373877107533314775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G003082P01AtanDown ^ 2)) * q11EdgeS000G003082P01AtanH5)) = q11EdgeS000G003082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P01AtanDown ^ 2) 4 1 q11EdgeS000G003082P01AtanH5 q11EdgeS000G003082P01AtanH4 q11EdgeS000G003082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_46798aabd743a690 : q11EdgeS000G003082P01AtanH3 = N3.frac (144687631504287515847166065400496588764738977612799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G003082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P01AtanH3_exact : hsum (-q11EdgeS000G003082P01AtanDown ^ 2) 3 3 = q11EdgeS000G003082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G003082P01AtanDown = N3.frac (3327359377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3327359377 : Int) * (3327359377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11071320423709828129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanDown) = N3.frac (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P01AtanDown ^ 2) = (q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanDown) := pow_two q11EdgeS000G003082P01AtanDown
  have hBridge8 : (q11EdgeS000G003082P01AtanDown ^ 2) = N3.frac (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P01AtanDown ^ 2)) = N3.frac (-11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P01AtanH3 = N3.frac (144687631504287515847166065400496588764738977612799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_46798aabd743a690
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P01AtanH4 = N3.frac (13298084373877107533314775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e16a200b6b5d6788
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11071320423709828129 : Int) * (13298084373877107533314775 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-147227353124722142676148345061454456906305975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P01AtanDown ^ 2)) * q11EdgeS000G003082P01AtanH4) = N3.frac (-147227353124722142676148345061454456906305975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-147227353124722142676148345061454456906305975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144687631504287515847166065400496588764738977612799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G003082P01AtanDown ^ 2)) * q11EdgeS000G003082P01AtanH4)) = N3.frac (144687631504287515847166065400496588764738977612799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144687631504287515847166065400496588764738977612799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144687631504287515847166065400496588764738977612799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G003082P01AtanDown ^ 2)) * q11EdgeS000G003082P01AtanH4)) = q11EdgeS000G003082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P01AtanDown ^ 2) 3 2 q11EdgeS000G003082P01AtanH4 q11EdgeS000G003082P01AtanH3 q11EdgeS000G003082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7a297bb99e7126c5 : q11EdgeS000G003082P01AtanH2 = N3.frac (1224417006475771682301540054036495566851967898469232025586050366280782389413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G003082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P01AtanH2_exact : hsum (-q11EdgeS000G003082P01AtanDown ^ 2) 2 4 = q11EdgeS000G003082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G003082P01AtanDown = N3.frac (3327359377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3327359377 : Int) * (3327359377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11071320423709828129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanDown) = N3.frac (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P01AtanDown ^ 2) = (q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanDown) := pow_two q11EdgeS000G003082P01AtanDown
  have hBridge8 : (q11EdgeS000G003082P01AtanDown ^ 2) = N3.frac (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P01AtanDown ^ 2)) = N3.frac (-11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P01AtanH2 = N3.frac (1224417006475771682301540054036495566851967898469232025586050366280782389413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7a297bb99e7126c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P01AtanH3 = N3.frac (144687631504287515847166065400496588764738977612799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_46798aabd743a690
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11071320423709828129 : Int) * (144687631504287515847166065400496588764738977612799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1601883129731619937022795669392923295688413114382478444546243000623071 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P01AtanDown ^ 2)) * q11EdgeS000G003082P01AtanH3) = N3.frac (-1601883129731619937022795669392923295688413114382478444546243000623071) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1601883129731619937022795669392923295688413114382478444546243000623071 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224417006475771682301540054036495566851967898469232025586050366280782389413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G003082P01AtanDown ^ 2)) * q11EdgeS000G003082P01AtanH3)) = N3.frac (1224417006475771682301540054036495566851967898469232025586050366280782389413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224417006475771682301540054036495566851967898469232025586050366280782389413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224417006475771682301540054036495566851967898469232025586050366280782389413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G003082P01AtanDown ^ 2)) * q11EdgeS000G003082P01AtanH3)) = q11EdgeS000G003082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P01AtanDown ^ 2) 2 3 q11EdgeS000G003082P01AtanH3 q11EdgeS000G003082P01AtanH2 q11EdgeS000G003082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_500355e2bb698f75 : q11EdgeS000G003082P01AtanH1 = N3.frac (2467051470575640212306336298039891006304576710883375951163077722059766883593759511538187378232547003) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G003082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P01AtanH1_exact : hsum (-q11EdgeS000G003082P01AtanDown ^ 2) 1 5 = q11EdgeS000G003082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G003082P01AtanDown = N3.frac (3327359377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3327359377 : Int) * (3327359377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11071320423709828129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanDown) = N3.frac (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P01AtanDown ^ 2) = (q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanDown) := pow_two q11EdgeS000G003082P01AtanDown
  have hBridge8 : (q11EdgeS000G003082P01AtanDown ^ 2) = N3.frac (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P01AtanDown ^ 2)) = N3.frac (-11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P01AtanH1 = N3.frac (2467051470575640212306336298039891006304576710883375951163077722059766883593759511538187378232547003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_500355e2bb698f75
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P01AtanH2 = N3.frac (1224417006475771682301540054036495566851967898469232025586050366280782389413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7a297bb99e7126c5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11071320423709828129 : Int) * (1224417006475771682301540054036495566851967898469232025586050366280782389413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-13555913010932859913772585941686061547012438557998125755334974896899682880323738333832179198277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P01AtanDown ^ 2)) * q11EdgeS000G003082P01AtanH2) = N3.frac (-13555913010932859913772585941686061547012438557998125755334974896899682880323738333832179198277) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-13555913010932859913772585941686061547012438557998125755334974896899682880323738333832179198277 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467051470575640212306336298039891006304576710883375951163077722059766883593759511538187378232547003 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G003082P01AtanDown ^ 2)) * q11EdgeS000G003082P01AtanH2)) = N3.frac (2467051470575640212306336298039891006304576710883375951163077722059766883593759511538187378232547003) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467051470575640212306336298039891006304576710883375951163077722059766883593759511538187378232547003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467051470575640212306336298039891006304576710883375951163077722059766883593759511538187378232547003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G003082P01AtanDown ^ 2)) * q11EdgeS000G003082P01AtanH2)) = q11EdgeS000G003082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P01AtanDown ^ 2) 1 4 q11EdgeS000G003082P01AtanH2 q11EdgeS000G003082P01AtanH1 q11EdgeS000G003082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9f50129cb7ab858f : q11EdgeS000G003082P01AtanH0 = N3.frac (8947468514053805735706181618388202470722794495829161529566804548259667615990796457472052548358502407996668127319135020500453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G003082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P01AtanH0_exact : hsum (-q11EdgeS000G003082P01AtanDown ^ 2) 0 6 = q11EdgeS000G003082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G003082P01AtanDown = N3.frac (3327359377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3327359377 : Int) * (3327359377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11071320423709828129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanDown) = N3.frac (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P01AtanDown ^ 2) = (q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanDown) := pow_two q11EdgeS000G003082P01AtanDown
  have hBridge8 : (q11EdgeS000G003082P01AtanDown ^ 2) = N3.frac (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P01AtanDown ^ 2)) = N3.frac (-11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P01AtanH0 = N3.frac (8947468514053805735706181618388202470722794495829161529566804548259667615990796457472052548358502407996668127319135020500453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9f50129cb7ab858f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P01AtanH1 = N3.frac (2467051470575640212306336298039891006304576710883375951163077722059766883593759511538187378232547003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_500355e2bb698f75
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11071320423709828129 : Int) * (2467051470575640212306336298039891006304576710883375951163077722059766883593759511538187378232547003 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-27313517332527451578312602233673829636076324097942391430122153676394297558281919668600757175177928736363566435044047387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P01AtanDown ^ 2)) * q11EdgeS000G003082P01AtanH1) = N3.frac (-27313517332527451578312602233673829636076324097942391430122153676394297558281919668600757175177928736363566435044047387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-27313517332527451578312602233673829636076324097942391430122153676394297558281919668600757175177928736363566435044047387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947468514053805735706181618388202470722794495829161529566804548259667615990796457472052548358502407996668127319135020500453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G003082P01AtanDown ^ 2)) * q11EdgeS000G003082P01AtanH1)) = N3.frac (8947468514053805735706181618388202470722794495829161529566804548259667615990796457472052548358502407996668127319135020500453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947468514053805735706181618388202470722794495829161529566804548259667615990796457472052548358502407996668127319135020500453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947468514053805735706181618388202470722794495829161529566804548259667615990796457472052548358502407996668127319135020500453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G003082P01AtanDown ^ 2)) * q11EdgeS000G003082P01AtanH1)) = q11EdgeS000G003082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P01AtanDown ^ 2) 0 5 q11EdgeS000G003082P01AtanH1 q11EdgeS000G003082P01AtanH0 q11EdgeS000G003082P01AtanH1_exact hBridge33
theorem q11EdgeS000G003082P01AtanP0_exact : (q11EdgeS000G003082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G003082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G003082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G003082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_62cf1a3366160262 : q11EdgeS000G003082P01AtanP1 = N3.frac (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G003082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P01AtanP1_exact : (q11EdgeS000G003082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G003082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G003082P01AtanP1 = N3.frac (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62cf1a3366160262
  have hBridge2 : q11EdgeS000G003082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G003082P01AtanDown = N3.frac (3327359377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3327359377 : Int) * (3327359377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11071320423709828129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanDown) = N3.frac (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P01AtanDown ^ 2) = (q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanDown) := pow_two q11EdgeS000G003082P01AtanDown
  have hBridge10 : (q11EdgeS000G003082P01AtanDown ^ 2) = N3.frac (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11071320423709828129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11071320423709828129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P01AtanP0 * (q11EdgeS000G003082P01AtanDown ^ 2)) = N3.frac (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11071320423709828129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11071320423709828129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P01AtanP0 * (q11EdgeS000G003082P01AtanDown ^ 2)) = q11EdgeS000G003082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P01AtanDown ^ 2) 0 q11EdgeS000G003082P01AtanP0 q11EdgeS000G003082P01AtanP1 q11EdgeS000G003082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6d349471132a4a60 : q11EdgeS000G003082P01AtanP2 = N3.frac (122574135924454368252339013106719640641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G003082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P01AtanP2_exact : (q11EdgeS000G003082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G003082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G003082P01AtanP2 = N3.frac (122574135924454368252339013106719640641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6d349471132a4a60
  have hBridge2 : q11EdgeS000G003082P01AtanP1 = N3.frac (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62cf1a3366160262
  have hBridge3 : q11EdgeS000G003082P01AtanDown = N3.frac (3327359377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3327359377 : Int) * (3327359377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11071320423709828129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanDown) = N3.frac (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P01AtanDown ^ 2) = (q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanDown) := pow_two q11EdgeS000G003082P01AtanDown
  have hBridge10 : (q11EdgeS000G003082P01AtanDown ^ 2) = N3.frac (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11071320423709828129 : Int) * (11071320423709828129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (122574135924454368252339013106719640641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P01AtanP1 * (q11EdgeS000G003082P01AtanDown ^ 2)) = N3.frac (122574135924454368252339013106719640641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122574135924454368252339013106719640641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (122574135924454368252339013106719640641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P01AtanP1 * (q11EdgeS000G003082P01AtanDown ^ 2)) = q11EdgeS000G003082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P01AtanDown ^ 2) 1 q11EdgeS000G003082P01AtanP1 q11EdgeS000G003082P01AtanP2 q11EdgeS000G003082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4b54e23a792e5e99 : q11EdgeS000G003082P01AtanP3 = N3.frac (1357057534478996201930730862890524637511173390986753390689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G003082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P01AtanP3_exact : (q11EdgeS000G003082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G003082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G003082P01AtanP3 = N3.frac (1357057534478996201930730862890524637511173390986753390689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4b54e23a792e5e99
  have hBridge2 : q11EdgeS000G003082P01AtanP2 = N3.frac (122574135924454368252339013106719640641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6d349471132a4a60
  have hBridge3 : q11EdgeS000G003082P01AtanDown = N3.frac (3327359377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3327359377 : Int) * (3327359377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11071320423709828129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanDown) = N3.frac (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P01AtanDown ^ 2) = (q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanDown) := pow_two q11EdgeS000G003082P01AtanDown
  have hBridge10 : (q11EdgeS000G003082P01AtanDown ^ 2) = N3.frac (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (122574135924454368252339013106719640641 : Int) * (11071320423709828129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1357057534478996201930730862890524637511173390986753390689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P01AtanP2 * (q11EdgeS000G003082P01AtanDown ^ 2)) = N3.frac (1357057534478996201930730862890524637511173390986753390689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1357057534478996201930730862890524637511173390986753390689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1357057534478996201930730862890524637511173390986753390689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P01AtanP2 * (q11EdgeS000G003082P01AtanDown ^ 2)) = q11EdgeS000G003082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P01AtanDown ^ 2) 2 q11EdgeS000G003082P01AtanP2 q11EdgeS000G003082P01AtanP3 q11EdgeS000G003082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_adaf21b21f07dd09 : q11EdgeS000G003082P01AtanP4 = N3.frac (15024418797626614925619711497450875108470262489598766361518336364544178890881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G003082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P01AtanP4_exact : (q11EdgeS000G003082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G003082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G003082P01AtanP4 = N3.frac (15024418797626614925619711497450875108470262489598766361518336364544178890881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_adaf21b21f07dd09
  have hBridge2 : q11EdgeS000G003082P01AtanP3 = N3.frac (1357057534478996201930730862890524637511173390986753390689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4b54e23a792e5e99
  have hBridge3 : q11EdgeS000G003082P01AtanDown = N3.frac (3327359377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3327359377 : Int) * (3327359377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11071320423709828129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanDown) = N3.frac (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P01AtanDown ^ 2) = (q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanDown) := pow_two q11EdgeS000G003082P01AtanDown
  have hBridge10 : (q11EdgeS000G003082P01AtanDown ^ 2) = N3.frac (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1357057534478996201930730862890524637511173390986753390689 : Int) * (11071320423709828129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (15024418797626614925619711497450875108470262489598766361518336364544178890881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P01AtanP3 * (q11EdgeS000G003082P01AtanDown ^ 2)) = N3.frac (15024418797626614925619711497450875108470262489598766361518336364544178890881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15024418797626614925619711497450875108470262489598766361518336364544178890881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (15024418797626614925619711497450875108470262489598766361518336364544178890881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P01AtanP3 * (q11EdgeS000G003082P01AtanDown ^ 2)) = q11EdgeS000G003082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P01AtanDown ^ 2) 3 q11EdgeS000G003082P01AtanP3 q11EdgeS000G003082P01AtanP4 q11EdgeS000G003082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c5c5c8500be3abea : q11EdgeS000G003082P01AtanP5 = N3.frac (166340154688533400838801867546351900005384500336923765569014132968866239141213360202618355391649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G003082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P01AtanP5_exact : (q11EdgeS000G003082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G003082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G003082P01AtanP5 = N3.frac (166340154688533400838801867546351900005384500336923765569014132968866239141213360202618355391649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c5c5c8500be3abea
  have hBridge2 : q11EdgeS000G003082P01AtanP4 = N3.frac (15024418797626614925619711497450875108470262489598766361518336364544178890881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_adaf21b21f07dd09
  have hBridge3 : q11EdgeS000G003082P01AtanDown = N3.frac (3327359377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3327359377 : Int) * (3327359377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11071320423709828129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanDown) = N3.frac (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P01AtanDown ^ 2) = (q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanDown) := pow_two q11EdgeS000G003082P01AtanDown
  have hBridge10 : (q11EdgeS000G003082P01AtanDown ^ 2) = N3.frac (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15024418797626614925619711497450875108470262489598766361518336364544178890881 : Int) * (11071320423709828129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (166340154688533400838801867546351900005384500336923765569014132968866239141213360202618355391649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P01AtanP4 * (q11EdgeS000G003082P01AtanDown ^ 2)) = N3.frac (166340154688533400838801867546351900005384500336923765569014132968866239141213360202618355391649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (166340154688533400838801867546351900005384500336923765569014132968866239141213360202618355391649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (166340154688533400838801867546351900005384500336923765569014132968866239141213360202618355391649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P01AtanP4 * (q11EdgeS000G003082P01AtanDown ^ 2)) = q11EdgeS000G003082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P01AtanDown ^ 2) 4 q11EdgeS000G003082P01AtanP4 q11EdgeS000G003082P01AtanP5 q11EdgeS000G003082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9b2a06fb7a411554 : q11EdgeS000G003082P01AtanP6 = N3.frac (1841605151886211965404404688687880449916600018504251636538048852443334338939164993592578062384663385456238271894721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G003082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P01AtanP6_exact : (q11EdgeS000G003082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G003082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G003082P01AtanP6 = N3.frac (1841605151886211965404404688687880449916600018504251636538048852443334338939164993592578062384663385456238271894721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9b2a06fb7a411554
  have hBridge2 : q11EdgeS000G003082P01AtanP5 = N3.frac (166340154688533400838801867546351900005384500336923765569014132968866239141213360202618355391649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c5c5c8500be3abea
  have hBridge3 : q11EdgeS000G003082P01AtanDown = N3.frac (3327359377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3327359377 : Int) * (3327359377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11071320423709828129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanDown) = N3.frac (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P01AtanDown ^ 2) = (q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanDown) := pow_two q11EdgeS000G003082P01AtanDown
  have hBridge10 : (q11EdgeS000G003082P01AtanDown ^ 2) = N3.frac (11071320423709828129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (166340154688533400838801867546351900005384500336923765569014132968866239141213360202618355391649 : Int) * (11071320423709828129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1841605151886211965404404688687880449916600018504251636538048852443334338939164993592578062384663385456238271894721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P01AtanP5 * (q11EdgeS000G003082P01AtanDown ^ 2)) = N3.frac (1841605151886211965404404688687880449916600018504251636538048852443334338939164993592578062384663385456238271894721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1841605151886211965404404688687880449916600018504251636538048852443334338939164993592578062384663385456238271894721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1841605151886211965404404688687880449916600018504251636538048852443334338939164993592578062384663385456238271894721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P01AtanP5 * (q11EdgeS000G003082P01AtanDown ^ 2)) = q11EdgeS000G003082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P01AtanDown ^ 2) 5 q11EdgeS000G003082P01AtanP5 q11EdgeS000G003082P01AtanP6 q11EdgeS000G003082P01AtanP5_exact hBridge19
def q11EdgeS000G003082P01AtanSeries : QI := ⟨((467889063784879700881318840881713943357584588928538070407608953385602236464983316302210761766473052303157671502572524768847686812464353657549077652108817690023 : Rat) / (45045 * 2 ^ 520)), ((467889063925498864330302710944340455411061825640560952506530976983003066608429118749063717260370818341518207558703613119278465238617151334293965229780369969753 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G003082P01AtanShifted : QI := ⟨((467889063784879700881318840881713943357584588928538070407608953385602236464983316302210761766473052303157671502572524768847686812464353657549077652108817690023 : Rat) / (45045 * 2 ^ 520)), ((467889063925498864330302710944340455411061825640560952506530976983003066608429118749063717260370818341518207558703613119278465238617151334293965229780369969753 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G003082P01AtanPositive : QI := ⟨((4623350320028237179262219482581740189901758338878140969679467419295266322785479509012377780626167296912830699680643929483866245900352921779664964348463078817982395781145999307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4623350320030919276968481039141571519220412905460793562830153231412552791492733533875513784830617261592701539440282127180987132880270942710955596357040228072420290464238749749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G003082P01AtanValue : QI := ⟨((861890738479 : Rat) / 549755813888), ((53868171155 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_c6f3d7cc2ee39177 : q11EdgeS000G003082P01AtanSeries.lo = N3.frac (467889063784879700881318840881713943357584588928538070407608953385602236464983316302210761766473052303157671502572524768847686812464353657549077652108817690023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_304df7a8b484c785 : q11EdgeS000G003082P01AtanSeries.hi = N3.frac (467889063925498864330302710944340455411061825640560952506530976983003066608429118749063717260370818341518207558703613119278465238617151334293965229780369969753) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P01AtanSeries_exact : atser q11EdgeS000G003082P01AtanRatio = q11EdgeS000G003082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G003082P01AtanRatio q11EdgeS000G003082P01AtanDown q11EdgeS000G003082P01AtanUp q11EdgeS000G003082P01AtanH0 q11EdgeS000G003082P01AtanP6 q11EdgeS000G003082P01AtanSeries
    q11EdgeS000G003082P01AtanDown_exact q11EdgeS000G003082P01AtanUp_exact q11EdgeS000G003082P01AtanH0_exact q11EdgeS000G003082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P01AtanDown = N3.frac (3327359377) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G003082P01AtanUp = N3.frac (1663679689) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G003082P01AtanH0 = N3.frac (8947468514053805735706181618388202470722794495829161529566804548259667615990796457472052548358502407996668127319135020500453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9f50129cb7ab858f
  have hBridge7 : q11EdgeS000G003082P01AtanP6 = N3.frac (1841605151886211965404404688687880449916600018504251636538048852443334338939164993592578062384663385456238271894721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9b2a06fb7a411554
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (3327359377 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3327359377 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G003082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (3327359377 : Int) * (8947468514053805735706181618388202470722794495829161529566804548259667615990796457472052548358502407996668127319135020500453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (29771443260649186797238347124809021117134058233341148005451769861578054072970211738468015762217408944924793478192353781991269522297781 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanH0) = N3.frac (29771443260649186797238347124809021117134058233341148005451769861578054072970211738468015762217408944924793478192353781991269522297781) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3327359377 : Int) * (1841605151886211965404404688687880449916600018504251636538048852443334338939164993592578062384663385456238271894721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6127682170860096620097945538008384841284977939528495197202472666461417873815326873980409533480100696586379837135175476148817 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanP6) = N3.frac (6127682170860096620097945538008384841284977939528495197202472666461417873815326873980409533480100696586379837135175476148817) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6127682170860096620097945538008384841284977939528495197202472666461417873815326873980409533480100696586379837135175476148817 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (6127682170860096620097945538008384841284977939528495197202472666461417873815326873980409533480100696586379837135175476148817 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanP6) / (13 : Rat)) = N3.frac (6127682170860096620097945538008384841284977939528495197202472666461417873815326873980409533480100696586379837135175476148817) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((29771443260649186797238347124809021117134058233341148005451769861578054072970211738468015762217408944924793478192353781991269522297781 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (6127682170860096620097945538008384841284977939528495197202472666461417873815326873980409533480100696586379837135175476148817 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (467889063784879700881318840881713943357584588928538070407608953385602236464983316302210761766473052303157671502572524768847686812464353657549077652108817690023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanH0) - ((q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanP6) / (13 : Rat))) = N3.frac (467889063784879700881318840881713943357584588928538070407608953385602236464983316302210761766473052303157671502572524768847686812464353657549077652108817690023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((29771443260649186797238347124809021117134058233341148005451769861578054072970211738468015762217408944924793478192353781991269522297781 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (6127682170860096620097945538008384841284977939528495197202472666461417873815326873980409533480100696586379837135175476148817 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (467889063784879700881318840881756408195028649398115349170187351492552341362104248773927374902051629929023211717809209006914703910291697269820424418158528991833 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanH0) + ((q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanP6) / (13 : Rat))) = N3.frac (467889063784879700881318840881756408195028649398115349170187351492552341362104248773927374902051629929023211717809209006914703910291697269820424418158528991833) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1663679689 : Int) * 1099511627776 - (3327359377 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G003082P01AtanUp - q11EdgeS000G003082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((467889063784879700881318840881756408195028649398115349170187351492552341362104248773927374902051629929023211717809209006914703910291697269820424418158528991833 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (467889063925498864330302710944340455411061825640560952506530976983003066608429118749063717260370818341518207558703613119278465238617151334293965229780369969753 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanH0) + ((q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G003082P01AtanUp - q11EdgeS000G003082P01AtanDown)) = N3.frac (467889063925498864330302710944340455411061825640560952506530976983003066608429118749063717260370818341518207558703613119278465238617151334293965229780369969753) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G003082P01AtanSeries.lo = N3.frac (467889063784879700881318840881713943357584588928538070407608953385602236464983316302210761766473052303157671502572524768847686812464353657549077652108817690023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6f3d7cc2ee39177
  have hBridge52 : q11EdgeS000G003082P01AtanSeries.hi = N3.frac (467889063925498864330302710944340455411061825640560952506530976983003066608429118749063717260370818341518207558703613119278465238617151334293965229780369969753) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_304df7a8b484c785
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (467889063784879700881318840881713943357584588928538070407608953385602236464983316302210761766473052303157671502572524768847686812464353657549077652108817690023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (467889063784879700881318840881713943357584588928538070407608953385602236464983316302210761766473052303157671502572524768847686812464353657549077652108817690023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanH0) - ((q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanP6) / (13 : Rat))) = q11EdgeS000G003082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (467889063925498864330302710944340455411061825640560952506530976983003066608429118749063717260370818341518207558703613119278465238617151334293965229780369969753 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (467889063925498864330302710944340455411061825640560952506530976983003066608429118749063717260370818341518207558703613119278465238617151334293965229780369969753 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanH0) + ((q11EdgeS000G003082P01AtanDown * q11EdgeS000G003082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G003082P01AtanUp - q11EdgeS000G003082P01AtanDown)) = q11EdgeS000G003082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f97df870686ff73c : q11EdgeS000G003082P01AtanShifted.lo = N3.frac (467889063784879700881318840881713943357584588928538070407608953385602236464983316302210761766473052303157671502572524768847686812464353657549077652108817690023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7b1cb4efe941bc30 : q11EdgeS000G003082P01AtanShifted.hi = N3.frac (467889063925498864330302710944340455411061825640560952506530976983003066608429118749063717260370818341518207558703613119278465238617151334293965229780369969753) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P01AtanShifted_exact : atanS q11EdgeS000G003082P01AtanReduced = q11EdgeS000G003082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G003082P01AtanReduced q11EdgeS000G003082P01AtanRatio q11EdgeS000G003082P01AtanIndex q11EdgeS000G003082P01AtanSeries q11EdgeS000G003082P01AtanShifted
    q11EdgeS000G003082P01AtanIndex_exact q11EdgeS000G003082P01AtanRatio_exact q11EdgeS000G003082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P01AtanSeries.lo = N3.frac (467889063784879700881318840881713943357584588928538070407608953385602236464983316302210761766473052303157671502572524768847686812464353657549077652108817690023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6f3d7cc2ee39177
  have hBridge5 : q11EdgeS000G003082P01AtanSeries.hi = N3.frac (467889063925498864330302710944340455411061825640560952506530976983003066608429118749063717260370818341518207558703613119278465238617151334293965229780369969753) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_304df7a8b484c785
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (467889063784879700881318840881713943357584588928538070407608953385602236464983316302210761766473052303157671502572524768847686812464353657549077652108817690023 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (467889063784879700881318840881713943357584588928538070407608953385602236464983316302210761766473052303157671502572524768847686812464353657549077652108817690023 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G003082P01AtanSeries.lo) = N3.frac (467889063784879700881318840881713943357584588928538070407608953385602236464983316302210761766473052303157671502572524768847686812464353657549077652108817690023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (467889063925498864330302710944340455411061825640560952506530976983003066608429118749063717260370818341518207558703613119278465238617151334293965229780369969753 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (467889063925498864330302710944340455411061825640560952506530976983003066608429118749063717260370818341518207558703613119278465238617151334293965229780369969753 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G003082P01AtanSeries.hi) = N3.frac (467889063925498864330302710944340455411061825640560952506530976983003066608429118749063717260370818341518207558703613119278465238617151334293965229780369969753) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G003082P01AtanShifted.lo = N3.frac (467889063784879700881318840881713943357584588928538070407608953385602236464983316302210761766473052303157671502572524768847686812464353657549077652108817690023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f97df870686ff73c
  have hBridge17 : q11EdgeS000G003082P01AtanShifted.hi = N3.frac (467889063925498864330302710944340455411061825640560952506530976983003066608429118749063717260370818341518207558703613119278465238617151334293965229780369969753) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b1cb4efe941bc30
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (467889063784879700881318840881713943357584588928538070407608953385602236464983316302210761766473052303157671502572524768847686812464353657549077652108817690023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (467889063784879700881318840881713943357584588928538070407608953385602236464983316302210761766473052303157671502572524768847686812464353657549077652108817690023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G003082P01AtanSeries.lo) = q11EdgeS000G003082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (467889063925498864330302710944340455411061825640560952506530976983003066608429118749063717260370818341518207558703613119278465238617151334293965229780369969753 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (467889063925498864330302710944340455411061825640560952506530976983003066608429118749063717260370818341518207558703613119278465238617151334293965229780369969753 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G003082P01AtanSeries.hi) = q11EdgeS000G003082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G003082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_117ec700528232da : q11EdgeS000G003082P01AtanPositive.lo = N3.frac (4623350320028237179262219482581740189901758338878140969679467419295266322785479509012377780626167296912830699680643929483866245900352921779664964348463078817982395781145999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_42826717d0e78166 : q11EdgeS000G003082P01AtanPositive.hi = N3.frac (4623350320030919276968481039141571519220412905460793562830153231412552791492733533875513784830617261592701539440282127180987132880270942710955596357040228072420290464238749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P01AtanPositive_exact : atanP q11EdgeS000G003082P01AtanMagnitude = q11EdgeS000G003082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G003082P01AtanMagnitude q11EdgeS000G003082P01AtanReduced q11EdgeS000G003082P01AtanShifted q11EdgeS000G003082P01AtanPositive
    q11EdgeS000G003082P01AtanReduced_exact q11EdgeS000G003082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P01AtanMagnitude = N3.frac (5078490538002987211823) (15368607925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15368607925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15368607924999999999 rfl
  have hInt7 : (1 : Int) * 15368607925000000000 < (5078490538002987211823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5063121930077987211822 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G003082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G003082P01AtanShifted.lo = N3.frac (467889063784879700881318840881713943357584588928538070407608953385602236464983316302210761766473052303157671502572524768847686812464353657549077652108817690023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f97df870686ff73c
  have hBridge24 : q11EdgeS000G003082P01AtanShifted.hi = N3.frac (467889063925498864330302710944340455411061825640560952506530976983003066608429118749063717260370818341518207558703613119278465238617151334293965229780369969753) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b1cb4efe941bc30
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (467889063925498864330302710944340455411061825640560952506530976983003066608429118749063717260370818341518207558703613119278465238617151334293965229780369969753 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4623350320028237179262219482581740189901758338878140969679467419295266322785479509012377780626167296912830699680643929483866245900352921779664964348463078817982395781145999307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G003082P01AtanShifted.hi) = N3.frac (4623350320028237179262219482581740189901758338878140969679467419295266322785479509012377780626167296912830699680643929483866245900352921779664964348463078817982395781145999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (467889063784879700881318840881713943357584588928538070407608953385602236464983316302210761766473052303157671502572524768847686812464353657549077652108817690023 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4623350320030919276968481039141571519220412905460793562830153231412552791492733533875513784830617261592701539440282127180987132880270942710955596357040228072420290464238749749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G003082P01AtanShifted.lo) = N3.frac (4623350320030919276968481039141571519220412905460793562830153231412552791492733533875513784830617261592701539440282127180987132880270942710955596357040228072420290464238749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G003082P01AtanPositive.lo = N3.frac (4623350320028237179262219482581740189901758338878140969679467419295266322785479509012377780626167296912830699680643929483866245900352921779664964348463078817982395781145999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_117ec700528232da
  have hBridge46 : q11EdgeS000G003082P01AtanPositive.hi = N3.frac (4623350320030919276968481039141571519220412905460793562830153231412552791492733533875513784830617261592701539440282127180987132880270942710955596357040228072420290464238749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42826717d0e78166
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4623350320028237179262219482581740189901758338878140969679467419295266322785479509012377780626167296912830699680643929483866245900352921779664964348463078817982395781145999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4623350320028237179262219482581740189901758338878140969679467419295266322785479509012377780626167296912830699680643929483866245900352921779664964348463078817982395781145999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G003082P01AtanShifted.hi) = q11EdgeS000G003082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4623350320030919276968481039141571519220412905460793562830153231412552791492733533875513784830617261592701539440282127180987132880270942710955596357040228072420290464238749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4623350320030919276968481039141571519220412905460793562830153231412552791492733533875513784830617261592701539440282127180987132880270942710955596357040228072420290464238749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G003082P01AtanShifted.lo) = q11EdgeS000G003082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G003082P01AtanValue_exact : atanI q11EdgeS000G003082P01AtanArgument = q11EdgeS000G003082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G003082P01AtanArgument q11EdgeS000G003082P01AtanMagnitude q11EdgeS000G003082P01AtanPositive q11EdgeS000G003082P01AtanValue
    q11EdgeS000G003082P01AtanMagnitude_exact q11EdgeS000G003082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P01AtanArgument = N3.frac (5078490538002987211823) (15368607925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15368607925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15368607924999999999 rfl
  have hInt7 : (0 : Int) * 15368607925000000000 ≤ (5078490538002987211823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5078490538002987211823 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G003082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G003082P01AtanPositive.lo = N3.frac (4623350320028237179262219482581740189901758338878140969679467419295266322785479509012377780626167296912830699680643929483866245900352921779664964348463078817982395781145999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_117ec700528232da
  have hBridge10 : q11EdgeS000G003082P01AtanPositive.hi = N3.frac (4623350320030919276968481039141571519220412905460793562830153231412552791492733533875513784830617261592701539440282127180987132880270942710955596357040228072420290464238749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42826717d0e78166
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1723781476958 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4623350320028237179262219482581740189901758338878140969679467419295266322785479509012377780626167296912830699680643929483866245900352921779664964348463078817982395781145999307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 180703268504369979848936436594298863557281501272723004126999490383369769063855681662022141500878296476936233847021159500772612396786972995226696991384418240112748749737951232 rfl
  have hInt13 : (4623350320028237179262219482581740189901758338878140969679467419295266322785479509012377780626167296912830699680643929483866245900352921779664964348463078817982395781145999307 : Int) * 1099511627776 < ((1723781476958 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2768294330149264230845946161277685212674691318007474064718497703134437168117115624832315884675528758700297579883497708471431214025401177606516973513884420159887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G003082P01AtanPositive.lo) = N3.frac (1723781476958) 1099511627776 := root129_rdn_cert (1723781476958 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1723781476960 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4623350320030919276968481039141571519220412905460793562830153231412552791492733533875513784830617261592701539440282127180987132880270942710955596357040228072420290464238749749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 180703284716655729865689473878110292873435021010551667107652533277322128277127974074844683234965006855557754904783363467156603174401074683952796910829954745878453218101428223 rfl
  have hInt17 : (4623350320030919276968481039141571519220412905460793562830153231412552791492733533875513784830617261592701539440282127180987132880270942710955596357040228072420290464238749749 : Int) * 1099511627776 ≤ (1723781476960 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2768294313936978480829193123993873783358537798269645401737844660240484808903843332419493342941442048321676058825735504505047223247787075917790873594438883654121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G003082P01AtanPositive.hi) = N3.frac (1723781476960) 1099511627776 := root129_rup_cert (1723781476960 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G003082P01AtanValue.lo = N3.frac (861890738479) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G003082P01AtanValue.hi = N3.frac (53868171155) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1723781476958 : Int) * 549755813888 = (861890738479 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G003082P01AtanPositive.lo) = q11EdgeS000G003082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1723781476960 : Int) * 34359738368 = (53868171155 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G003082P01AtanPositive.hi) = q11EdgeS000G003082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G003082P01 : EV := ⟨⟨((-39998972341 : Rat) / 68719476736), ((-159995889363 : Rat) / 274877906944)⟩, ⟨((779246672457 : Rat) / 1099511627776), ((389623336229 : Rat) / 549755813888)⟩, ⟨((861890738479 : Rat) / 549755813888), ((53868171155 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS000G003082P01AtU_exact : edge q11EdgeS000G003082P01U q11EdgeS000G003082Y = q11EdgeS000G003082P01 := by
  refine q11Edge082_exact q11EdgeS000G003082P01U q11EdgeS000G003082Y q11EdgeS000G003082P01LogArgument q11EdgeS000G003082P01AtanArgument q11EdgeS000G003082P01LogValue q11EdgeS000G003082P01AtanValue q11EdgeS000G003082P01
    q11EdgeS000G003082P01LogArgument_exact q11EdgeS000G003082P01AtanArgument_exact q11EdgeS000G003082P01LogValue_exact q11EdgeS000G003082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P01U = N3.frac (5078490538002987211823) (2500018015988219322500) := rfl
  have hBridge5 : q11EdgeS000G003082Y = N3.frac (6147443170000000) (1000007206395287729) := rfl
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
  have hInt17 : 0 < (2500018015988219322500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500018015988219322499 rfl
  have hInt18 : (0 : Int) * 2500018015988219322500 ≤ (5078490538002987211823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5078490538002987211823 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G003082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000007206395287729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000007206395287728 rfl
  have hInt22 : (0 : Int) * 1000007206395287729 ≤ (6147443170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6147443170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G003082P01LogValue.lo = N3.frac (779246672457) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G003082P01LogValue.hi = N3.frac (389623336229) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (779246672457 : Int) * (1099511627776 : Int) = (779246672457 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P01LogValue.lo) = N3.frac (779246672457) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (389623336229 : Int) * (549755813888 : Int) = (389623336229 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P01LogValue.hi) = N3.frac (389623336229) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G003082P01AtanValue.lo = N3.frac (861890738479) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G003082P01AtanValue.hi = N3.frac (53868171155) (34359738368) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((779246672457 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-320264955319 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P01LogValue.lo) - (1 : Rat)) = N3.frac (-320264955319) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2500018015988219322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748798878228533020521670901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5078490538002987211823 : Int) * (-320264955319 : Int) * (2748798878228533020521670901760000 : Int) = (-1626462545241490970883021483536537 : Int) * 2500018015988219322500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P01LogValue.lo) - (1 : Rat))) = N3.frac (-1626462545241490970883021483536537) (2748798878228533020521670901760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4294998247232082844565110784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6147443170000000 : Int) * (861890738479 : Int) * (4294998247232082844565110784 : Int) = (41393940105851443268984375 : Int) * 1000007206395287729 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G003082Y * q11EdgeS000G003082P01AtanValue.lo) = N3.frac (41393940105851443268984375) (4294998247232082844565110784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748798878228533020521670901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4294998247232082844565110784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2748798878228533020521670901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1626462545241490970883021483536537 : Int) * 4294998247232082844565110784 + (41393940105851443268984375 : Int) * 2748798878228533020521670901760000) * (2748798878228533020521670901760000 : Int) = (-1599970423573746047190871483536537 : Int) * 2748798878228533020521670901760000 * 4294998247232082844565110784 := rfl
  have hBridge57 : ((q11EdgeS000G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P01AtanValue.lo)) = N3.frac (-1599970423573746047190871483536537) (2748798878228533020521670901760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((389623336229 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-160132477659 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P01LogValue.hi) - (1 : Rat)) = N3.frac (-160132477659) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2500018015988219322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1374399439114266510260835450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5078490538002987211823 : Int) * (-160132477659 : Int) * (1374399439114266510260835450880000 : Int) = (-813231272618206240172509248162357 : Int) * 2500018015988219322500 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P01LogValue.hi) - (1 : Rat))) = N3.frac (-813231272618206240172509248162357) (1374399439114266510260835450880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (268437390452005177785319424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6147443170000000 : Int) * (53868171155 : Int) * (268437390452005177785319424 : Int) = (2587121256618716885546875 : Int) * 1000007206395287729 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS000G003082Y * q11EdgeS000G003082P01AtanValue.hi) = N3.frac (2587121256618716885546875) (268437390452005177785319424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1374399439114266510260835450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (268437390452005177785319424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1374399439114266510260835450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-813231272618206240172509248162357 : Int) * 268437390452005177785319424 + (2587121256618716885546875 : Int) * 1374399439114266510260835450880000) * (1374399439114266510260835450880000 : Int) = (-799985211784318409718509248162357 : Int) * 1374399439114266510260835450880000 * 268437390452005177785319424 := rfl
  have hBridge77 : ((q11EdgeS000G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P01AtanValue.hi)) = N3.frac (-799985211784318409718509248162357) (1374399439114266510260835450880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748798878228533020521670901760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-639983557456 : Int) * 2748798878228533020521670901760000 ≤ (-1599970423573746047190871483536537 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2732990312743179618366509482508288 rfl
  have hInt80 : (-1599970423573746047190871483536537 : Int) * 1099511627776 < ((-639983557456 : Int)+1) * 2748798878228533020521670901760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15808565485353402155161419251711 rfl
  have hBridge81 : (rdn ((q11EdgeS000G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P01AtanValue.lo))) = N3.frac (-639983557456) 1099511627776 := root129_rdn_cert (-639983557456 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374399439114266510260835450880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-639983557452 : Int)-1) * 1374399439114266510260835450880000 < (-799985211784318409718509248162357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52124501187397390936557609811967 rfl
  have hInt84 : (-799985211784318409718509248162357 : Int) * 1099511627776 ≤ (-639983557452 : Int) * 1374399439114266510260835450880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1322274937926869119324277841068032 rfl
  have hBridge85 : (rup ((q11EdgeS000G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P01AtanValue.hi))) = N3.frac (-639983557452) 1099511627776 := root129_rup_cert (-639983557452 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G003082P01.g.lo = N3.frac (-39998972341) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-639983557456 : Int) * 68719476736 = (-39998972341 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P01AtanValue.lo))) = q11EdgeS000G003082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G003082P01.g.hi = N3.frac (-159995889363) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-639983557452 : Int) * 274877906944 = (-159995889363 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P01AtanValue.hi))) = q11EdgeS000G003082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G003082P01.l.lo = N3.frac (779246672457) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (779246672457 : Int) * 1099511627776 = (779246672457 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P01LogValue.lo) = q11EdgeS000G003082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G003082P01.l.hi = N3.frac (389623336229) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (389623336229 : Int) * 549755813888 = (389623336229 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P01LogValue.hi) = q11EdgeS000G003082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G003082P01.a.lo = N3.frac (861890738479) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (861890738479 : Int) * 549755813888 = (861890738479 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G003082P01AtanValue.lo = q11EdgeS000G003082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G003082P01.a.hi = N3.frac (53868171155) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (53868171155 : Int) * 34359738368 = (53868171155 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS000G003082P01AtanValue.hi = q11EdgeS000G003082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G003082P01_exact : edge (q11EdgeS000G003082X - pinnedEdge 1) q11EdgeS000G003082Y = q11EdgeS000G003082P01 := by
  rw [q11EdgeS000G003082P01U_exact]
  exact q11EdgeS000G003082P01AtU_exact

end Li2Lean.P0.Q11Data
end
