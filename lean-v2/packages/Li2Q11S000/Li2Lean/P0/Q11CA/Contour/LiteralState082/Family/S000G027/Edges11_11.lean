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
def q11EdgeS000G027082F02U : Rat := ((1533576779623597158469 : Rat) / 312639066994466405000)
def q11EdgeS000G027082F02LogArgument : Rat := ((2352085639383708483014662848752611098423961 : Rat) / 97743186211170453044118890673624025000000)
def q11EdgeS000G027082F02AtanArgument : Rat := ((1533576779623597158469 : Rat) / 15096369862500000000)
theorem q11EdgeS000G027082F02U_exact : q11EdgeS000G027082X + frequencyEdge 2 = q11EdgeS000G027082F02U := by
  have hBridge1 : q11EdgeS000G027082X = N3.frac (751979112137431145969) (312639066994466405000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751979112137431145969 : Int) * 2 + (5 : Int) * 312639066994466405000) * (312639066994466405000 : Int) = (1533576779623597158469 : Int) * 312639066994466405000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G027082X + frequencyEdge 2) = N3.frac (1533576779623597158469) (312639066994466405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G027082F02U = N3.frac (1533576779623597158469) (312639066994466405000) := rfl
  have hInt9 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1533576779623597158469 : Int) * 312639066994466405000 = (1533576779623597158469 : Int) * 312639066994466405000 := rfl
  have hBridge12 : (q11EdgeS000G027082X + frequencyEdge 2) = q11EdgeS000G027082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G027082F02LogArgument_exact : q11EdgeS000G027082F02U ^ 2 + q11EdgeS000G027082Y ^ 2 = q11EdgeS000G027082F02LogArgument := by
  have hBridge1 : q11EdgeS000G027082F02U = N3.frac (1533576779623597158469) (312639066994466405000) := rfl
  have hInt2 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1533576779623597158469 : Int) * (1533576779623597158469 : Int) * (97743186211170453044118890673624025000000 : Int) = (2351857739000683084745756598752611098423961 : Int) * 312639066994466405000 * 312639066994466405000 := rfl
  have hBridge6 : (q11EdgeS000G027082F02U * q11EdgeS000G027082F02U) = N3.frac (2351857739000683084745756598752611098423961) (97743186211170453044118890673624025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F02U ^ 2) = (q11EdgeS000G027082F02U * q11EdgeS000G027082F02U) := pow_two q11EdgeS000G027082F02U
  have hBridge8 : (q11EdgeS000G027082F02U ^ 2) = N3.frac (2351857739000683084745756598752611098423961) (97743186211170453044118890673624025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2351857739000683084745756598752611098423961 : Int) * 3909727448446818121764755626944961 + (9116015321015930756250000000000 : Int) * 97743186211170453044118890673624025000000) * (97743186211170453044118890673624025000000 : Int) = (2352085639383708483014662848752611098423961 : Int) * 97743186211170453044118890673624025000000 * 3909727448446818121764755626944961 := rfl
  have hBridge21 : ((q11EdgeS000G027082F02U ^ 2) + (q11EdgeS000G027082Y ^ 2)) = N3.frac (2352085639383708483014662848752611098423961) (97743186211170453044118890673624025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G027082F02LogArgument = N3.frac (2352085639383708483014662848752611098423961) (97743186211170453044118890673624025000000) := rfl
  have hInt23 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2352085639383708483014662848752611098423961 : Int) * 97743186211170453044118890673624025000000 = (2352085639383708483014662848752611098423961 : Int) * 97743186211170453044118890673624025000000 := rfl
  have hBridge26 : ((q11EdgeS000G027082F02U ^ 2) + (q11EdgeS000G027082Y ^ 2)) = q11EdgeS000G027082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G027082F02AtanArgument_exact : q11EdgeS000G027082F02U / q11EdgeS000G027082Y = q11EdgeS000G027082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G027082F02U = N3.frac (1533576779623597158469) (312639066994466405000) := rfl
  have hBridge2 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3019273972500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1533576779623597158469 : Int) * 62527813398893281 * (15096369862500000000 : Int) = (1533576779623597158469 : Int) * 312639066994466405000 * (3019273972500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G027082F02U / q11EdgeS000G027082Y) = N3.frac (1533576779623597158469) (15096369862500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G027082F02AtanArgument = N3.frac (1533576779623597158469) (15096369862500000000) := rfl
  have hInt10 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1533576779623597158469 : Int) * 15096369862500000000 = (1533576779623597158469 : Int) * 15096369862500000000 := rfl
  have hBridge13 : (q11EdgeS000G027082F02U / q11EdgeS000G027082Y) = q11EdgeS000G027082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G027082F02LogK : Int := 5
def q11EdgeS000G027082F02LogDown : Rat := ((826830496539 : Rat) / 1099511627776)
def q11EdgeS000G027082F02LogUp : Rat := ((206707624135 : Rat) / 274877906944)
def q11EdgeS000G027082F02LogY : Rat := ((-272681131237 : Rat) / 1926342124315)
theorem q11EdgeS000G027082F02LogK_exact : logRed q11EdgeS000G027082F02LogArgument = q11EdgeS000G027082F02LogK := by
  have hBridge1 : q11EdgeS000G027082F02LogArgument = N3.frac (2352085639383708483014662848752611098423961) (97743186211170453044118890673624025000000) := rfl
  have hInt2 : (97743186211170453044118890673624025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-27382543028273564524474701702385989518359 : Int) * 2352085639383708483014662848752611098423961 + (658931724278578615053222333993025600235615 : Int) * 97743186211170453044118890673624025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G027082F02LogArgument.num = (2352085639383708483014662848752611098423961 : Int) ∧ q11EdgeS000G027082F02LogArgument.den = (97743186211170453044118890673624025000000 : Nat) := N3.canonical hInt2 (-27382543028273564524474701702385989518359) (658931724278578615053222333993025600235615) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2352085639383708483014662848752611098423961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2352085639383708483014662848752611098423961 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2352085639383708483014662848752611098423961 = 140 := N3.log2 hInt5 hInt6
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
  have hInt21 : (2352085639383708483014662848752611098423961 : Int) * 1 * (1563890979378727248705902250777984400000000 : Int) = (2352085639383708483014662848752611098423961 : Int) * 97743186211170453044118890673624025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G027082F02LogArgument / pow2z (4 : Int)) = N3.frac (2352085639383708483014662848752611098423961) (1563890979378727248705902250777984400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1563890979378727248705902250777984400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563890979378727248705902250777984399999999 rfl
  have hInt41 : (4 : Int) * 1563890979378727248705902250777984400000000 < (2352085639383708483014662848752611098423961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800693000636216454220379543145895695271882 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G027082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G027082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G027082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2352085639383708483014662848752611098423961 : Int) - (Nat.log2 97743186211170453044118890673624025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G027082F02LogArgument (4) he hBridge42
theorem q11EdgeS000G027082F02LogDown_exact : rdn (q11EdgeS000G027082F02LogArgument / pow2z q11EdgeS000G027082F02LogK) = q11EdgeS000G027082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G027082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G027082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G027082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F02LogArgument = N3.frac (2352085639383708483014662848752611098423961) (97743186211170453044118890673624025000000) := rfl
  have hInt10 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3127781958757454497411804501555968800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2352085639383708483014662848752611098423961 : Int) * 1 * (3127781958757454497411804501555968800000000 : Int) = (2352085639383708483014662848752611098423961 : Int) * 97743186211170453044118890673624025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F02LogArgument / pow2z q11EdgeS000G027082F02LogK) = N3.frac (2352085639383708483014662848752611098423961) (3127781958757454497411804501555968800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3127781958757454497411804501555968800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826830496539 : Int) * 3127781958757454497411804501555968800000000 ≤ (2352085639383708483014662848752611098423961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2182926052210590126299638955220724071540736 rfl
  have hInt18 : (2352085639383708483014662848752611098423961 : Int) * 1099511627776 < ((826830496539 : Int)+1) * 3127781958757454497411804501555968800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 944855906546864371112165546335244728459263 rfl
  have hBridge19 : (rdn (q11EdgeS000G027082F02LogArgument / pow2z q11EdgeS000G027082F02LogK)) = N3.frac (826830496539) 1099511627776 := root129_rdn_cert (826830496539 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G027082F02LogDown = N3.frac (826830496539) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826830496539 : Int) * 1099511627776 = (826830496539 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G027082F02LogArgument / pow2z q11EdgeS000G027082F02LogK)) = q11EdgeS000G027082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G027082F02LogUp_exact : rup (q11EdgeS000G027082F02LogArgument / pow2z q11EdgeS000G027082F02LogK) = q11EdgeS000G027082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G027082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G027082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G027082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F02LogArgument = N3.frac (2352085639383708483014662848752611098423961) (97743186211170453044118890673624025000000) := rfl
  have hInt10 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3127781958757454497411804501555968800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2352085639383708483014662848752611098423961 : Int) * 1 * (3127781958757454497411804501555968800000000 : Int) = (2352085639383708483014662848752611098423961 : Int) * 97743186211170453044118890673624025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F02LogArgument / pow2z q11EdgeS000G027082F02LogK) = N3.frac (2352085639383708483014662848752611098423961) (3127781958757454497411804501555968800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3127781958757454497411804501555968800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826830496540 : Int)-1) * 3127781958757454497411804501555968800000000 < (2352085639383708483014662848752611098423961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2182926052210590126299638955220724071540735 rfl
  have hInt18 : (2352085639383708483014662848752611098423961 : Int) * 1099511627776 ≤ (826830496540 : Int) * 3127781958757454497411804501555968800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 944855906546864371112165546335244728459264 rfl
  have hBridge19 : (rup (q11EdgeS000G027082F02LogArgument / pow2z q11EdgeS000G027082F02LogK)) = N3.frac (826830496540) 1099511627776 := root129_rup_cert (826830496540 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G027082F02LogUp = N3.frac (206707624135) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826830496540 : Int) * 274877906944 = (206707624135 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G027082F02LogArgument / pow2z q11EdgeS000G027082F02LogK)) = q11EdgeS000G027082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G027082F02LogY_exact : logCoordinate q11EdgeS000G027082F02LogDown = q11EdgeS000G027082F02LogY := by
  have hBridge1 : q11EdgeS000G027082F02LogDown = N3.frac (826830496539) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((826830496539 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-272681131237 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G027082F02LogDown - (1 : Rat)) = N3.frac (-272681131237) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((826830496539 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1926342124315 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G027082F02LogDown + (1 : Rat)) = N3.frac (1926342124315) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-272681131237 : Int) * 1099511627776 * (1926342124315 : Int) = (-272681131237 : Int) * 1099511627776 * (1926342124315 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G027082F02LogDown - (1 : Rat)) / (q11EdgeS000G027082F02LogDown + (1 : Rat))) = N3.frac (-272681131237) (1926342124315) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G027082F02LogDown = ((q11EdgeS000G027082F02LogDown - (1 : Rat)) / (q11EdgeS000G027082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G027082F02LogDown = N3.frac (-272681131237) (1926342124315) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G027082F02LogY = N3.frac (-272681131237) (1926342124315) := rfl
  have hInt23 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-272681131237 : Int) * 1926342124315 = (-272681131237 : Int) * 1926342124315 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G027082F02LogDown = q11EdgeS000G027082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G027082F02LogH0 : Rat := ((70128675372017936235705440066584480454488196559446652283776601332569099467738875451316576579077863101419942965678114629130116 : Rat) / 69657745045733890422531894977352568986986994616579071187043497563482793423475209245685525339927541221594129972800684091796875)
def q11EdgeS000G027082F02LogH1 : Rat := ((6333539513287337195401049721463351435907275759040560168058804084254480006060537631910933968684857889 : Rat) / 18771655182919997488644928095966973813335408141759018325544961526900851409372340399160509590538671875)
def q11EdgeS000G027082F02LogH2 : Rat := ((1026442332938290383190524283531019411108514744852093216859148947049463796256 : Rat) / 5058662724081792737727012118363612280466303314467385152502755843440004546875)
def q11EdgeS000G027082F02LogH3 : Rat := ((197831864083747071131695451198927084812209943269449 : Rat) / 1363229204172607120638700263424501717572644600461875)
def q11EdgeS000G027082F02LogH4 : Rat := ((41487928773008906210762996 : Rat) / 367368604011132264507703275)
def q11EdgeS000G027082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G027082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G027082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G027082F02LogP1 : Rat := ((74354999332690017150169 : Rat) / 3710793979910426914219225)
def q11EdgeS000G027082F02LogP2 : Rat := ((5528665925764332895704245201041743348296728561 : Rat) / 13769991961339465865037376398227290076491359600625)
def q11EdgeS000G027082F02LogP3 : Rat := ((411083951220873008355847138690822295142616713706139541873846968276809 : Rat) / 51097603273553461997242546650137497782487912267347324772755109529697015625)
def q11EdgeS000G027082F02LogP4 : Rat := ((30566146918707588097257483417144158476747206690041557076541655923294793513254772294913130721 : Rat) / 189612678615353509986312405009767412255913213553121397227726884110109610195680206052126359500390625)
def q11EdgeS000G027082F02LogP5 : Rat := ((2272745833743407736863404900965260094798347279039676719091788385572892843339544559014969307064558652847522184241849 : Rat) / 703613586320544347702342373508611807949363581985647183707510076398816095186618275208944700403308497187819494674754384765625)
def q11EdgeS000G027082F02LogP6 : Rat := ((168990014951365098937140197270298513000527365055583794419780010212744577579562037208920645314219660472424023347697460375908434806847222481 : Rat) / 2610965060301461475652870057552233693896729524481937611529013277598979750074751244309530550062324663211618625408500620513906373122084612031494140625)
theorem q11EdgeS000G027082F02LogH6_exact : hsum (q11EdgeS000G027082F02LogY ^ 2) 6 0 = q11EdgeS000G027082F02LogH6 := by
  have hBridge1 : q11EdgeS000G027082F02LogY = N3.frac (-272681131237) (1926342124315) := rfl
  have hInt2 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272681131237 : Int) * (-272681131237 : Int) * (3710793979910426914219225 : Int) = (74354999332690017150169 : Int) * 1926342124315 * 1926342124315 := rfl
  have hBridge6 : (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogY) = N3.frac (74354999332690017150169) (3710793979910426914219225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F02LogY ^ 2) = (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogY) := pow_two q11EdgeS000G027082F02LogY
  have hBridge8 : (q11EdgeS000G027082F02LogY ^ 2) = N3.frac (74354999332690017150169) (3710793979910426914219225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G027082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G027082F02LogH5_exact : hsum (q11EdgeS000G027082F02LogY ^ 2) 5 1 = q11EdgeS000G027082F02LogH5 := by
  have hBridge1 : q11EdgeS000G027082F02LogY = N3.frac (-272681131237) (1926342124315) := rfl
  have hInt2 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272681131237 : Int) * (-272681131237 : Int) * (3710793979910426914219225 : Int) = (74354999332690017150169 : Int) * 1926342124315 * 1926342124315 := rfl
  have hBridge6 : (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogY) = N3.frac (74354999332690017150169) (3710793979910426914219225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F02LogY ^ 2) = (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogY) := pow_two q11EdgeS000G027082F02LogY
  have hBridge8 : (q11EdgeS000G027082F02LogY ^ 2) = N3.frac (74354999332690017150169) (3710793979910426914219225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74354999332690017150169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3710793979910426914219225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G027082F02LogY ^ 2) * q11EdgeS000G027082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G027082F02LogY ^ 2) * q11EdgeS000G027082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G027082F02LogY ^ 2) * q11EdgeS000G027082F02LogH6)) = q11EdgeS000G027082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082F02LogY ^ 2) 5 0 q11EdgeS000G027082F02LogH6 q11EdgeS000G027082F02LogH5 q11EdgeS000G027082F02LogH6_exact hBridge32
theorem q11EdgeS000G027082F02LogH4_exact : hsum (q11EdgeS000G027082F02LogY ^ 2) 4 2 = q11EdgeS000G027082F02LogH4 := by
  have hBridge1 : q11EdgeS000G027082F02LogY = N3.frac (-272681131237) (1926342124315) := rfl
  have hInt2 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272681131237 : Int) * (-272681131237 : Int) * (3710793979910426914219225 : Int) = (74354999332690017150169 : Int) * 1926342124315 * 1926342124315 := rfl
  have hBridge6 : (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogY) = N3.frac (74354999332690017150169) (3710793979910426914219225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F02LogY ^ 2) = (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogY) := pow_two q11EdgeS000G027082F02LogY
  have hBridge8 : (q11EdgeS000G027082F02LogY ^ 2) = N3.frac (74354999332690017150169) (3710793979910426914219225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F02LogH4 = N3.frac (41487928773008906210762996) (367368604011132264507703275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40818733779014696056411475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74354999332690017150169 : Int) * (1 : Int) * (40818733779014696056411475 : Int) = (74354999332690017150169 : Int) * 3710793979910426914219225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G027082F02LogY ^ 2) * q11EdgeS000G027082F02LogH5) = N3.frac (74354999332690017150169) (40818733779014696056411475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40818733779014696056411475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (367368604011132264507703275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40818733779014696056411475 + (74354999332690017150169 : Int) * 9) * (367368604011132264507703275 : Int) = (41487928773008906210762996 : Int) * 9 * 40818733779014696056411475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G027082F02LogY ^ 2) * q11EdgeS000G027082F02LogH5)) = N3.frac (41487928773008906210762996) (367368604011132264507703275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (367368604011132264507703275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (367368604011132264507703275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41487928773008906210762996 : Int) * 367368604011132264507703275 = (41487928773008906210762996 : Int) * 367368604011132264507703275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G027082F02LogY ^ 2) * q11EdgeS000G027082F02LogH5)) = q11EdgeS000G027082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082F02LogY ^ 2) 4 1 q11EdgeS000G027082F02LogH5 q11EdgeS000G027082F02LogH4 q11EdgeS000G027082F02LogH5_exact hBridge32
theorem q11EdgeS000G027082F02LogH3_exact : hsum (q11EdgeS000G027082F02LogY ^ 2) 3 3 = q11EdgeS000G027082F02LogH3 := by
  have hBridge1 : q11EdgeS000G027082F02LogY = N3.frac (-272681131237) (1926342124315) := rfl
  have hInt2 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272681131237 : Int) * (-272681131237 : Int) * (3710793979910426914219225 : Int) = (74354999332690017150169 : Int) * 1926342124315 * 1926342124315 := rfl
  have hBridge6 : (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogY) = N3.frac (74354999332690017150169) (3710793979910426914219225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F02LogY ^ 2) = (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogY) := pow_two q11EdgeS000G027082F02LogY
  have hBridge8 : (q11EdgeS000G027082F02LogY ^ 2) = N3.frac (74354999332690017150169) (3710793979910426914219225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F02LogH3 = N3.frac (197831864083747071131695451198927084812209943269449) (1363229204172607120638700263424501717572644600461875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082F02LogH4 = N3.frac (41487928773008906210762996) (367368604011132264507703275) := rfl
  have hInt19 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (367368604011132264507703275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1363229204172607120638700263424501717572644600461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74354999332690017150169 : Int) * (41487928773008906210762996 : Int) * (1363229204172607120638700263424501717572644600461875 : Int) = (3084834916231768183309699281141125158975000346324 : Int) * 3710793979910426914219225 * 367368604011132264507703275 := rfl
  have hBridge23 : ((q11EdgeS000G027082F02LogY ^ 2) * q11EdgeS000G027082F02LogH4) = N3.frac (3084834916231768183309699281141125158975000346324) (1363229204172607120638700263424501717572644600461875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1363229204172607120638700263424501717572644600461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1363229204172607120638700263424501717572644600461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1363229204172607120638700263424501717572644600461875 + (3084834916231768183309699281141125158975000346324 : Int) * 7) * (1363229204172607120638700263424501717572644600461875 : Int) = (197831864083747071131695451198927084812209943269449 : Int) * 7 * 1363229204172607120638700263424501717572644600461875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G027082F02LogY ^ 2) * q11EdgeS000G027082F02LogH4)) = N3.frac (197831864083747071131695451198927084812209943269449) (1363229204172607120638700263424501717572644600461875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1363229204172607120638700263424501717572644600461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1363229204172607120638700263424501717572644600461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197831864083747071131695451198927084812209943269449 : Int) * 1363229204172607120638700263424501717572644600461875 = (197831864083747071131695451198927084812209943269449 : Int) * 1363229204172607120638700263424501717572644600461875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G027082F02LogY ^ 2) * q11EdgeS000G027082F02LogH4)) = q11EdgeS000G027082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082F02LogY ^ 2) 3 2 q11EdgeS000G027082F02LogH4 q11EdgeS000G027082F02LogH3 q11EdgeS000G027082F02LogH4_exact hBridge32
theorem q11EdgeS000G027082F02LogH2_exact : hsum (q11EdgeS000G027082F02LogY ^ 2) 2 4 = q11EdgeS000G027082F02LogH2 := by
  have hBridge1 : q11EdgeS000G027082F02LogY = N3.frac (-272681131237) (1926342124315) := rfl
  have hInt2 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272681131237 : Int) * (-272681131237 : Int) * (3710793979910426914219225 : Int) = (74354999332690017150169 : Int) * 1926342124315 * 1926342124315 := rfl
  have hBridge6 : (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogY) = N3.frac (74354999332690017150169) (3710793979910426914219225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F02LogY ^ 2) = (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogY) := pow_two q11EdgeS000G027082F02LogY
  have hBridge8 : (q11EdgeS000G027082F02LogY ^ 2) = N3.frac (74354999332690017150169) (3710793979910426914219225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F02LogH2 = N3.frac (1026442332938290383190524283531019411108514744852093216859148947049463796256) (5058662724081792737727012118363612280466303314467385152502755843440004546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082F02LogH3 = N3.frac (197831864083747071131695451198927084812209943269449) (1363229204172607120638700263424501717572644600461875) := rfl
  have hInt19 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1363229204172607120638700263424501717572644600461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5058662724081792737727012118363612280466303314467385152502755843440004546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74354999332690017150169 : Int) * (197831864083747071131695451198927084812209943269449 : Int) * (5058662724081792737727012118363612280466303314467385152502755843440004546875 : Int) = (14709788121931835645121859858296955015254081958616186358597778361462886881 : Int) * 3710793979910426914219225 * 1363229204172607120638700263424501717572644600461875 := rfl
  have hBridge23 : ((q11EdgeS000G027082F02LogY ^ 2) * q11EdgeS000G027082F02LogH3) = N3.frac (14709788121931835645121859858296955015254081958616186358597778361462886881) (5058662724081792737727012118363612280466303314467385152502755843440004546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5058662724081792737727012118363612280466303314467385152502755843440004546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5058662724081792737727012118363612280466303314467385152502755843440004546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5058662724081792737727012118363612280466303314467385152502755843440004546875 + (14709788121931835645121859858296955015254081958616186358597778361462886881 : Int) * 5) * (5058662724081792737727012118363612280466303314467385152502755843440004546875 : Int) = (1026442332938290383190524283531019411108514744852093216859148947049463796256 : Int) * 5 * 5058662724081792737727012118363612280466303314467385152502755843440004546875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G027082F02LogY ^ 2) * q11EdgeS000G027082F02LogH3)) = N3.frac (1026442332938290383190524283531019411108514744852093216859148947049463796256) (5058662724081792737727012118363612280466303314467385152502755843440004546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5058662724081792737727012118363612280466303314467385152502755843440004546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5058662724081792737727012118363612280466303314467385152502755843440004546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1026442332938290383190524283531019411108514744852093216859148947049463796256 : Int) * 5058662724081792737727012118363612280466303314467385152502755843440004546875 = (1026442332938290383190524283531019411108514744852093216859148947049463796256 : Int) * 5058662724081792737727012118363612280466303314467385152502755843440004546875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G027082F02LogY ^ 2) * q11EdgeS000G027082F02LogH3)) = q11EdgeS000G027082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082F02LogY ^ 2) 2 3 q11EdgeS000G027082F02LogH3 q11EdgeS000G027082F02LogH2 q11EdgeS000G027082F02LogH3_exact hBridge32
theorem q11EdgeS000G027082F02LogH1_exact : hsum (q11EdgeS000G027082F02LogY ^ 2) 1 5 = q11EdgeS000G027082F02LogH1 := by
  have hBridge1 : q11EdgeS000G027082F02LogY = N3.frac (-272681131237) (1926342124315) := rfl
  have hInt2 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272681131237 : Int) * (-272681131237 : Int) * (3710793979910426914219225 : Int) = (74354999332690017150169 : Int) * 1926342124315 * 1926342124315 := rfl
  have hBridge6 : (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogY) = N3.frac (74354999332690017150169) (3710793979910426914219225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F02LogY ^ 2) = (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogY) := pow_two q11EdgeS000G027082F02LogY
  have hBridge8 : (q11EdgeS000G027082F02LogY ^ 2) = N3.frac (74354999332690017150169) (3710793979910426914219225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F02LogH1 = N3.frac (6333539513287337195401049721463351435907275759040560168058804084254480006060537631910933968684857889) (18771655182919997488644928095966973813335408141759018325544961526900851409372340399160509590538671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082F02LogH2 = N3.frac (1026442332938290383190524283531019411108514744852093216859148947049463796256) (5058662724081792737727012118363612280466303314467385152502755843440004546875) := rfl
  have hInt19 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5058662724081792737727012118363612280466303314467385152502755843440004546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18771655182919997488644928095966973813335408141759018325544961526900851409372340399160509590538671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74354999332690017150169 : Int) * (1026442332938290383190524283531019411108514744852093216859148947049463796256 : Int) * (18771655182919997488644928095966973813335408141759018325544961526900851409372340399160509590538671875 : Int) = (76321118980671365852740356141026831462139711787554059543816908620862869603090832190764105171967264 : Int) * 3710793979910426914219225 * 5058662724081792737727012118363612280466303314467385152502755843440004546875 := rfl
  have hBridge23 : ((q11EdgeS000G027082F02LogY ^ 2) * q11EdgeS000G027082F02LogH2) = N3.frac (76321118980671365852740356141026831462139711787554059543816908620862869603090832190764105171967264) (18771655182919997488644928095966973813335408141759018325544961526900851409372340399160509590538671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18771655182919997488644928095966973813335408141759018325544961526900851409372340399160509590538671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18771655182919997488644928095966973813335408141759018325544961526900851409372340399160509590538671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18771655182919997488644928095966973813335408141759018325544961526900851409372340399160509590538671875 + (76321118980671365852740356141026831462139711787554059543816908620862869603090832190764105171967264 : Int) * 3) * (18771655182919997488644928095966973813335408141759018325544961526900851409372340399160509590538671875 : Int) = (6333539513287337195401049721463351435907275759040560168058804084254480006060537631910933968684857889 : Int) * 3 * 18771655182919997488644928095966973813335408141759018325544961526900851409372340399160509590538671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G027082F02LogY ^ 2) * q11EdgeS000G027082F02LogH2)) = N3.frac (6333539513287337195401049721463351435907275759040560168058804084254480006060537631910933968684857889) (18771655182919997488644928095966973813335408141759018325544961526900851409372340399160509590538671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18771655182919997488644928095966973813335408141759018325544961526900851409372340399160509590538671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18771655182919997488644928095966973813335408141759018325544961526900851409372340399160509590538671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6333539513287337195401049721463351435907275759040560168058804084254480006060537631910933968684857889 : Int) * 18771655182919997488644928095966973813335408141759018325544961526900851409372340399160509590538671875 = (6333539513287337195401049721463351435907275759040560168058804084254480006060537631910933968684857889 : Int) * 18771655182919997488644928095966973813335408141759018325544961526900851409372340399160509590538671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G027082F02LogY ^ 2) * q11EdgeS000G027082F02LogH2)) = q11EdgeS000G027082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082F02LogY ^ 2) 1 4 q11EdgeS000G027082F02LogH2 q11EdgeS000G027082F02LogH1 q11EdgeS000G027082F02LogH2_exact hBridge32
theorem q11EdgeS000G027082F02LogH0_exact : hsum (q11EdgeS000G027082F02LogY ^ 2) 0 6 = q11EdgeS000G027082F02LogH0 := by
  have hBridge1 : q11EdgeS000G027082F02LogY = N3.frac (-272681131237) (1926342124315) := rfl
  have hInt2 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272681131237 : Int) * (-272681131237 : Int) * (3710793979910426914219225 : Int) = (74354999332690017150169 : Int) * 1926342124315 * 1926342124315 := rfl
  have hBridge6 : (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogY) = N3.frac (74354999332690017150169) (3710793979910426914219225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F02LogY ^ 2) = (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogY) := pow_two q11EdgeS000G027082F02LogY
  have hBridge8 : (q11EdgeS000G027082F02LogY ^ 2) = N3.frac (74354999332690017150169) (3710793979910426914219225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F02LogH0 = N3.frac (70128675372017936235705440066584480454488196559446652283776601332569099467738875451316576579077863101419942965678114629130116) (69657745045733890422531894977352568986986994616579071187043497563482793423475209245685525339927541221594129972800684091796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082F02LogH1 = N3.frac (6333539513287337195401049721463351435907275759040560168058804084254480006060537631910933968684857889) (18771655182919997488644928095966973813335408141759018325544961526900851409372340399160509590538671875) := rfl
  have hInt19 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18771655182919997488644928095966973813335408141759018325544961526900851409372340399160509590538671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69657745045733890422531894977352568986986994616579071187043497563482793423475209245685525339927541221594129972800684091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74354999332690017150169 : Int) * (6333539513287337195401049721463351435907275759040560168058804084254480006060537631910933968684857889 : Int) * (69657745045733890422531894977352568986986994616579071187043497563482793423475209245685525339927541221594129972800684091796875 : Int) = (470930326284045813173545089231911467501201942867581096733103769086306044263666205631051239150321879825812992877430537333241 : Int) * 3710793979910426914219225 * 18771655182919997488644928095966973813335408141759018325544961526900851409372340399160509590538671875 := rfl
  have hBridge23 : ((q11EdgeS000G027082F02LogY ^ 2) * q11EdgeS000G027082F02LogH1) = N3.frac (470930326284045813173545089231911467501201942867581096733103769086306044263666205631051239150321879825812992877430537333241) (69657745045733890422531894977352568986986994616579071187043497563482793423475209245685525339927541221594129972800684091796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69657745045733890422531894977352568986986994616579071187043497563482793423475209245685525339927541221594129972800684091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69657745045733890422531894977352568986986994616579071187043497563482793423475209245685525339927541221594129972800684091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69657745045733890422531894977352568986986994616579071187043497563482793423475209245685525339927541221594129972800684091796875 + (470930326284045813173545089231911467501201942867581096733103769086306044263666205631051239150321879825812992877430537333241 : Int) * 1) * (69657745045733890422531894977352568986986994616579071187043497563482793423475209245685525339927541221594129972800684091796875 : Int) = (70128675372017936235705440066584480454488196559446652283776601332569099467738875451316576579077863101419942965678114629130116 : Int) * 1 * 69657745045733890422531894977352568986986994616579071187043497563482793423475209245685525339927541221594129972800684091796875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G027082F02LogY ^ 2) * q11EdgeS000G027082F02LogH1)) = N3.frac (70128675372017936235705440066584480454488196559446652283776601332569099467738875451316576579077863101419942965678114629130116) (69657745045733890422531894977352568986986994616579071187043497563482793423475209245685525339927541221594129972800684091796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69657745045733890422531894977352568986986994616579071187043497563482793423475209245685525339927541221594129972800684091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69657745045733890422531894977352568986986994616579071187043497563482793423475209245685525339927541221594129972800684091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70128675372017936235705440066584480454488196559446652283776601332569099467738875451316576579077863101419942965678114629130116 : Int) * 69657745045733890422531894977352568986986994616579071187043497563482793423475209245685525339927541221594129972800684091796875 = (70128675372017936235705440066584480454488196559446652283776601332569099467738875451316576579077863101419942965678114629130116 : Int) * 69657745045733890422531894977352568986986994616579071187043497563482793423475209245685525339927541221594129972800684091796875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G027082F02LogY ^ 2) * q11EdgeS000G027082F02LogH1)) = q11EdgeS000G027082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082F02LogY ^ 2) 0 5 q11EdgeS000G027082F02LogH1 q11EdgeS000G027082F02LogH0 q11EdgeS000G027082F02LogH1_exact hBridge32
theorem q11EdgeS000G027082F02LogP0_exact : (q11EdgeS000G027082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G027082F02LogP0 := by
  have hBridge1 : q11EdgeS000G027082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G027082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G027082F02LogP1_exact : (q11EdgeS000G027082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G027082F02LogP1 := by
  have hBridge1 : q11EdgeS000G027082F02LogP1 = N3.frac (74354999332690017150169) (3710793979910426914219225) := rfl
  have hBridge2 : q11EdgeS000G027082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G027082F02LogY = N3.frac (-272681131237) (1926342124315) := rfl
  have hInt4 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272681131237 : Int) * (-272681131237 : Int) * (3710793979910426914219225 : Int) = (74354999332690017150169 : Int) * 1926342124315 * 1926342124315 := rfl
  have hBridge8 : (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogY) = N3.frac (74354999332690017150169) (3710793979910426914219225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F02LogY ^ 2) = (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogY) := pow_two q11EdgeS000G027082F02LogY
  have hBridge10 : (q11EdgeS000G027082F02LogY ^ 2) = N3.frac (74354999332690017150169) (3710793979910426914219225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (74354999332690017150169 : Int) * (3710793979910426914219225 : Int) = (74354999332690017150169 : Int) * 1 * 3710793979910426914219225 := rfl
  have hBridge15 : (q11EdgeS000G027082F02LogP0 * (q11EdgeS000G027082F02LogY ^ 2)) = N3.frac (74354999332690017150169) (3710793979910426914219225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74354999332690017150169 : Int) * 3710793979910426914219225 = (74354999332690017150169 : Int) * 3710793979910426914219225 := rfl
  have hBridge19 : (q11EdgeS000G027082F02LogP0 * (q11EdgeS000G027082F02LogY ^ 2)) = q11EdgeS000G027082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F02LogY ^ 2) 0 q11EdgeS000G027082F02LogP0 q11EdgeS000G027082F02LogP1 q11EdgeS000G027082F02LogP0_exact hBridge19
theorem q11EdgeS000G027082F02LogP2_exact : (q11EdgeS000G027082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G027082F02LogP2 := by
  have hBridge1 : q11EdgeS000G027082F02LogP2 = N3.frac (5528665925764332895704245201041743348296728561) (13769991961339465865037376398227290076491359600625) := rfl
  have hBridge2 : q11EdgeS000G027082F02LogP1 = N3.frac (74354999332690017150169) (3710793979910426914219225) := rfl
  have hBridge3 : q11EdgeS000G027082F02LogY = N3.frac (-272681131237) (1926342124315) := rfl
  have hInt4 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272681131237 : Int) * (-272681131237 : Int) * (3710793979910426914219225 : Int) = (74354999332690017150169 : Int) * 1926342124315 * 1926342124315 := rfl
  have hBridge8 : (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogY) = N3.frac (74354999332690017150169) (3710793979910426914219225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F02LogY ^ 2) = (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogY) := pow_two q11EdgeS000G027082F02LogY
  have hBridge10 : (q11EdgeS000G027082F02LogY ^ 2) = N3.frac (74354999332690017150169) (3710793979910426914219225) := hBridge9.trans hBridge8
  have hInt11 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13769991961339465865037376398227290076491359600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74354999332690017150169 : Int) * (74354999332690017150169 : Int) * (13769991961339465865037376398227290076491359600625 : Int) = (5528665925764332895704245201041743348296728561 : Int) * 3710793979910426914219225 * 3710793979910426914219225 := rfl
  have hBridge15 : (q11EdgeS000G027082F02LogP1 * (q11EdgeS000G027082F02LogY ^ 2)) = N3.frac (5528665925764332895704245201041743348296728561) (13769991961339465865037376398227290076491359600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13769991961339465865037376398227290076491359600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13769991961339465865037376398227290076491359600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5528665925764332895704245201041743348296728561 : Int) * 13769991961339465865037376398227290076491359600625 = (5528665925764332895704245201041743348296728561 : Int) * 13769991961339465865037376398227290076491359600625 := rfl
  have hBridge19 : (q11EdgeS000G027082F02LogP1 * (q11EdgeS000G027082F02LogY ^ 2)) = q11EdgeS000G027082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F02LogY ^ 2) 1 q11EdgeS000G027082F02LogP1 q11EdgeS000G027082F02LogP2 q11EdgeS000G027082F02LogP1_exact hBridge19
theorem q11EdgeS000G027082F02LogP3_exact : (q11EdgeS000G027082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G027082F02LogP3 := by
  have hBridge1 : q11EdgeS000G027082F02LogP3 = N3.frac (411083951220873008355847138690822295142616713706139541873846968276809) (51097603273553461997242546650137497782487912267347324772755109529697015625) := rfl
  have hBridge2 : q11EdgeS000G027082F02LogP2 = N3.frac (5528665925764332895704245201041743348296728561) (13769991961339465865037376398227290076491359600625) := rfl
  have hBridge3 : q11EdgeS000G027082F02LogY = N3.frac (-272681131237) (1926342124315) := rfl
  have hInt4 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272681131237 : Int) * (-272681131237 : Int) * (3710793979910426914219225 : Int) = (74354999332690017150169 : Int) * 1926342124315 * 1926342124315 := rfl
  have hBridge8 : (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogY) = N3.frac (74354999332690017150169) (3710793979910426914219225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F02LogY ^ 2) = (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogY) := pow_two q11EdgeS000G027082F02LogY
  have hBridge10 : (q11EdgeS000G027082F02LogY ^ 2) = N3.frac (74354999332690017150169) (3710793979910426914219225) := hBridge9.trans hBridge8
  have hInt11 : (13769991961339465865037376398227290076491359600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51097603273553461997242546650137497782487912267347324772755109529697015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5528665925764332895704245201041743348296728561 : Int) * (74354999332690017150169 : Int) * (51097603273553461997242546650137497782487912267347324772755109529697015625 : Int) = (411083951220873008355847138690822295142616713706139541873846968276809 : Int) * 13769991961339465865037376398227290076491359600625 * 3710793979910426914219225 := rfl
  have hBridge15 : (q11EdgeS000G027082F02LogP2 * (q11EdgeS000G027082F02LogY ^ 2)) = N3.frac (411083951220873008355847138690822295142616713706139541873846968276809) (51097603273553461997242546650137497782487912267347324772755109529697015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51097603273553461997242546650137497782487912267347324772755109529697015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51097603273553461997242546650137497782487912267347324772755109529697015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (411083951220873008355847138690822295142616713706139541873846968276809 : Int) * 51097603273553461997242546650137497782487912267347324772755109529697015625 = (411083951220873008355847138690822295142616713706139541873846968276809 : Int) * 51097603273553461997242546650137497782487912267347324772755109529697015625 := rfl
  have hBridge19 : (q11EdgeS000G027082F02LogP2 * (q11EdgeS000G027082F02LogY ^ 2)) = q11EdgeS000G027082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F02LogY ^ 2) 2 q11EdgeS000G027082F02LogP2 q11EdgeS000G027082F02LogP3 q11EdgeS000G027082F02LogP2_exact hBridge19
theorem q11EdgeS000G027082F02LogP4_exact : (q11EdgeS000G027082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G027082F02LogP4 := by
  have hBridge1 : q11EdgeS000G027082F02LogP4 = N3.frac (30566146918707588097257483417144158476747206690041557076541655923294793513254772294913130721) (189612678615353509986312405009767412255913213553121397227726884110109610195680206052126359500390625) := rfl
  have hBridge2 : q11EdgeS000G027082F02LogP3 = N3.frac (411083951220873008355847138690822295142616713706139541873846968276809) (51097603273553461997242546650137497782487912267347324772755109529697015625) := rfl
  have hBridge3 : q11EdgeS000G027082F02LogY = N3.frac (-272681131237) (1926342124315) := rfl
  have hInt4 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272681131237 : Int) * (-272681131237 : Int) * (3710793979910426914219225 : Int) = (74354999332690017150169 : Int) * 1926342124315 * 1926342124315 := rfl
  have hBridge8 : (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogY) = N3.frac (74354999332690017150169) (3710793979910426914219225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F02LogY ^ 2) = (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogY) := pow_two q11EdgeS000G027082F02LogY
  have hBridge10 : (q11EdgeS000G027082F02LogY ^ 2) = N3.frac (74354999332690017150169) (3710793979910426914219225) := hBridge9.trans hBridge8
  have hInt11 : (51097603273553461997242546650137497782487912267347324772755109529697015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189612678615353509986312405009767412255913213553121397227726884110109610195680206052126359500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (411083951220873008355847138690822295142616713706139541873846968276809 : Int) * (74354999332690017150169 : Int) * (189612678615353509986312405009767412255913213553121397227726884110109610195680206052126359500390625 : Int) = (30566146918707588097257483417144158476747206690041557076541655923294793513254772294913130721 : Int) * 51097603273553461997242546650137497782487912267347324772755109529697015625 * 3710793979910426914219225 := rfl
  have hBridge15 : (q11EdgeS000G027082F02LogP3 * (q11EdgeS000G027082F02LogY ^ 2)) = N3.frac (30566146918707588097257483417144158476747206690041557076541655923294793513254772294913130721) (189612678615353509986312405009767412255913213553121397227726884110109610195680206052126359500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (189612678615353509986312405009767412255913213553121397227726884110109610195680206052126359500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (189612678615353509986312405009767412255913213553121397227726884110109610195680206052126359500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30566146918707588097257483417144158476747206690041557076541655923294793513254772294913130721 : Int) * 189612678615353509986312405009767412255913213553121397227726884110109610195680206052126359500390625 = (30566146918707588097257483417144158476747206690041557076541655923294793513254772294913130721 : Int) * 189612678615353509986312405009767412255913213553121397227726884110109610195680206052126359500390625 := rfl
  have hBridge19 : (q11EdgeS000G027082F02LogP3 * (q11EdgeS000G027082F02LogY ^ 2)) = q11EdgeS000G027082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F02LogY ^ 2) 3 q11EdgeS000G027082F02LogP3 q11EdgeS000G027082F02LogP4 q11EdgeS000G027082F02LogP3_exact hBridge19
theorem q11EdgeS000G027082F02LogP5_exact : (q11EdgeS000G027082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G027082F02LogP5 := by
  have hBridge1 : q11EdgeS000G027082F02LogP5 = N3.frac (2272745833743407736863404900965260094798347279039676719091788385572892843339544559014969307064558652847522184241849) (703613586320544347702342373508611807949363581985647183707510076398816095186618275208944700403308497187819494674754384765625) := rfl
  have hBridge2 : q11EdgeS000G027082F02LogP4 = N3.frac (30566146918707588097257483417144158476747206690041557076541655923294793513254772294913130721) (189612678615353509986312405009767412255913213553121397227726884110109610195680206052126359500390625) := rfl
  have hBridge3 : q11EdgeS000G027082F02LogY = N3.frac (-272681131237) (1926342124315) := rfl
  have hInt4 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272681131237 : Int) * (-272681131237 : Int) * (3710793979910426914219225 : Int) = (74354999332690017150169 : Int) * 1926342124315 * 1926342124315 := rfl
  have hBridge8 : (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogY) = N3.frac (74354999332690017150169) (3710793979910426914219225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F02LogY ^ 2) = (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogY) := pow_two q11EdgeS000G027082F02LogY
  have hBridge10 : (q11EdgeS000G027082F02LogY ^ 2) = N3.frac (74354999332690017150169) (3710793979910426914219225) := hBridge9.trans hBridge8
  have hInt11 : (189612678615353509986312405009767412255913213553121397227726884110109610195680206052126359500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (703613586320544347702342373508611807949363581985647183707510076398816095186618275208944700403308497187819494674754384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30566146918707588097257483417144158476747206690041557076541655923294793513254772294913130721 : Int) * (74354999332690017150169 : Int) * (703613586320544347702342373508611807949363581985647183707510076398816095186618275208944700403308497187819494674754384765625 : Int) = (2272745833743407736863404900965260094798347279039676719091788385572892843339544559014969307064558652847522184241849 : Int) * 189612678615353509986312405009767412255913213553121397227726884110109610195680206052126359500390625 * 3710793979910426914219225 := rfl
  have hBridge15 : (q11EdgeS000G027082F02LogP4 * (q11EdgeS000G027082F02LogY ^ 2)) = N3.frac (2272745833743407736863404900965260094798347279039676719091788385572892843339544559014969307064558652847522184241849) (703613586320544347702342373508611807949363581985647183707510076398816095186618275208944700403308497187819494674754384765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (703613586320544347702342373508611807949363581985647183707510076398816095186618275208944700403308497187819494674754384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (703613586320544347702342373508611807949363581985647183707510076398816095186618275208944700403308497187819494674754384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2272745833743407736863404900965260094798347279039676719091788385572892843339544559014969307064558652847522184241849 : Int) * 703613586320544347702342373508611807949363581985647183707510076398816095186618275208944700403308497187819494674754384765625 = (2272745833743407736863404900965260094798347279039676719091788385572892843339544559014969307064558652847522184241849 : Int) * 703613586320544347702342373508611807949363581985647183707510076398816095186618275208944700403308497187819494674754384765625 := rfl
  have hBridge19 : (q11EdgeS000G027082F02LogP4 * (q11EdgeS000G027082F02LogY ^ 2)) = q11EdgeS000G027082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F02LogY ^ 2) 4 q11EdgeS000G027082F02LogP4 q11EdgeS000G027082F02LogP5 q11EdgeS000G027082F02LogP4_exact hBridge19
theorem q11EdgeS000G027082F02LogP6_exact : (q11EdgeS000G027082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G027082F02LogP6 := by
  have hBridge1 : q11EdgeS000G027082F02LogP6 = N3.frac (168990014951365098937140197270298513000527365055583794419780010212744577579562037208920645314219660472424023347697460375908434806847222481) (2610965060301461475652870057552233693896729524481937611529013277598979750074751244309530550062324663211618625408500620513906373122084612031494140625) := rfl
  have hBridge2 : q11EdgeS000G027082F02LogP5 = N3.frac (2272745833743407736863404900965260094798347279039676719091788385572892843339544559014969307064558652847522184241849) (703613586320544347702342373508611807949363581985647183707510076398816095186618275208944700403308497187819494674754384765625) := rfl
  have hBridge3 : q11EdgeS000G027082F02LogY = N3.frac (-272681131237) (1926342124315) := rfl
  have hInt4 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272681131237 : Int) * (-272681131237 : Int) * (3710793979910426914219225 : Int) = (74354999332690017150169 : Int) * 1926342124315 * 1926342124315 := rfl
  have hBridge8 : (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogY) = N3.frac (74354999332690017150169) (3710793979910426914219225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F02LogY ^ 2) = (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogY) := pow_two q11EdgeS000G027082F02LogY
  have hBridge10 : (q11EdgeS000G027082F02LogY ^ 2) = N3.frac (74354999332690017150169) (3710793979910426914219225) := hBridge9.trans hBridge8
  have hInt11 : (703613586320544347702342373508611807949363581985647183707510076398816095186618275208944700403308497187819494674754384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2610965060301461475652870057552233693896729524481937611529013277598979750074751244309530550062324663211618625408500620513906373122084612031494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2272745833743407736863404900965260094798347279039676719091788385572892843339544559014969307064558652847522184241849 : Int) * (74354999332690017150169 : Int) * (2610965060301461475652870057552233693896729524481937611529013277598979750074751244309530550062324663211618625408500620513906373122084612031494140625 : Int) = (168990014951365098937140197270298513000527365055583794419780010212744577579562037208920645314219660472424023347697460375908434806847222481 : Int) * 703613586320544347702342373508611807949363581985647183707510076398816095186618275208944700403308497187819494674754384765625 * 3710793979910426914219225 := rfl
  have hBridge15 : (q11EdgeS000G027082F02LogP5 * (q11EdgeS000G027082F02LogY ^ 2)) = N3.frac (168990014951365098937140197270298513000527365055583794419780010212744577579562037208920645314219660472424023347697460375908434806847222481) (2610965060301461475652870057552233693896729524481937611529013277598979750074751244309530550062324663211618625408500620513906373122084612031494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2610965060301461475652870057552233693896729524481937611529013277598979750074751244309530550062324663211618625408500620513906373122084612031494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2610965060301461475652870057552233693896729524481937611529013277598979750074751244309530550062324663211618625408500620513906373122084612031494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (168990014951365098937140197270298513000527365055583794419780010212744577579562037208920645314219660472424023347697460375908434806847222481 : Int) * 2610965060301461475652870057552233693896729524481937611529013277598979750074751244309530550062324663211618625408500620513906373122084612031494140625 = (168990014951365098937140197270298513000527365055583794419780010212744577579562037208920645314219660472424023347697460375908434806847222481 : Int) * 2610965060301461475652870057552233693896729524481937611529013277598979750074751244309530550062324663211618625408500620513906373122084612031494140625 := rfl
  have hBridge19 : (q11EdgeS000G027082F02LogP5 * (q11EdgeS000G027082F02LogY ^ 2)) = q11EdgeS000G027082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F02LogY ^ 2) 5 q11EdgeS000G027082F02LogP5 q11EdgeS000G027082F02LogP6 q11EdgeS000G027082F02LogP5_exact hBridge19
def q11EdgeS000G027082F02LogPositive : QI := ⟨((1748616139975 : Rat) / 549755813888), ((3497232279993 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G027082F02LogPositive_exact : logPos q11EdgeS000G027082F02LogArgument q11EdgeS000G027082F02LogK = q11EdgeS000G027082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G027082F02LogArgument q11EdgeS000G027082F02LogK q11EdgeS000G027082F02LogDown q11EdgeS000G027082F02LogUp q11EdgeS000G027082F02LogY q11EdgeS000G027082F02LogH0 q11EdgeS000G027082F02LogP6 q11EdgeS000G027082F02LogPositive
    q11EdgeS000G027082F02LogDown_exact q11EdgeS000G027082F02LogUp_exact q11EdgeS000G027082F02LogY_exact q11EdgeS000G027082F02LogH0_exact q11EdgeS000G027082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F02LogDown = N3.frac (826830496539) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G027082F02LogUp = N3.frac (206707624135) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G027082F02LogY = N3.frac (-272681131237) (1926342124315) := rfl
  have hBridge7 : q11EdgeS000G027082F02LogH0 = N3.frac (70128675372017936235705440066584480454488196559446652283776601332569099467738875451316576579077863101419942965678114629130116) (69657745045733890422531894977352568986986994616579071187043497563482793423475209245685525339927541221594129972800684091796875) := rfl
  have hBridge8 : q11EdgeS000G027082F02LogP6 = N3.frac (168990014951365098937140197270298513000527365055583794419780010212744577579562037208920645314219660472424023347697460375908434806847222481) (2610965060301461475652870057552233693896729524481937611529013277598979750074751244309530550062324663211618625408500620513906373122084612031494140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (826830496539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 826830496538 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G027082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1926342124315 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1926342124314 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-272681131237 : Int) * 1 < (0 : Int) * 1926342124315 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272681131236 rfl
  have hBridge16 : q11EdgeS000G027082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G027082F02LogY) = N3.frac (272681131237) (1926342124315) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-272681131237) (1926342124315))
  have hInt18 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (69657745045733890422531894977352568986986994616579071187043497563482793423475209245685525339927541221594129972800684091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (134184648566391689304729523511515826557115114800978396908618979800746970853327545968072983631762782244980366482539082963477218652978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-272681131237 : Int) * (70128675372017936235705440066584480454488196559446652283776601332569099467738875451316576579077863101419942965678114629130116 : Int) * (134184648566391689304729523511515826557115114800978396908618979800746970853327545968072983631762782244980366482539082963477218652978515625 : Int) = (-19122766532594192668206292868071160733157757331693924463492793193956103694333411144587253022593091296799811308873128961884558744145033492 : Int) * 1926342124315 * 69657745045733890422531894977352568986986994616579071187043497563482793423475209245685525339927541221594129972800684091796875 := rfl
  have hBridge22 : (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogH0) = N3.frac (-19122766532594192668206292868071160733157757331693924463492793193956103694333411144587253022593091296799811308873128961884558744145033492) (134184648566391689304729523511515826557115114800978396908618979800746970853327545968072983631762782244980366482539082963477218652978515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (134184648566391689304729523511515826557115114800978396908618979800746970853327545968072983631762782244980366482539082963477218652978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (134184648566391689304729523511515826557115114800978396908618979800746970853327545968072983631762782244980366482539082963477218652978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-19122766532594192668206292868071160733157757331693924463492793193956103694333411144587253022593091296799811308873128961884558744145033492 : Int) * (134184648566391689304729523511515826557115114800978396908618979800746970853327545968072983631762782244980366482539082963477218652978515625 : Int) = (-38245533065188385336412585736142321466315514663387848926985586387912207388666822289174506045186182593599622617746257923769117488290066984 : Int) * 1 * 134184648566391689304729523511515826557115114800978396908618979800746970853327545968072983631762782244980366482539082963477218652978515625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogH0)) = N3.frac (-38245533065188385336412585736142321466315514663387848926985586387912207388666822289174506045186182593599622617746257923769117488290066984) (134184648566391689304729523511515826557115114800978396908618979800746970853327545968072983631762782244980366482539082963477218652978515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2610965060301461475652870057552233693896729524481937611529013277598979750074751244309530550062324663211618625408500620513906373122084612031494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5029611980773359373308284358191826162974345402421515498440096672425859454435664092008410635207448947378286353259031319979754069799013490381921030535037841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (272681131237 : Int) * (168990014951365098937140197270298513000527365055583794419780010212744577579562037208920645314219660472424023347697460375908434806847222481 : Int) * (5029611980773359373308284358191826162974345402421515498440096672425859454435664092008410635207448947378286353259031319979754069799013490381921030535037841796875 : Int) = (46080388444695778715579815345330337985662753080931452445830461233490604448932683677148767672045460339526636529985043274534695264661166219550497738997 : Int) * 1926342124315 * 2610965060301461475652870057552233693896729524481937611529013277598979750074751244309530550062324663211618625408500620513906373122084612031494140625 := rfl
  have hBridge32 : ((-q11EdgeS000G027082F02LogY) * q11EdgeS000G027082F02LogP6) = N3.frac (46080388444695778715579815345330337985662753080931452445830461233490604448932683677148767672045460339526636529985043274534695264661166219550497738997) (5029611980773359373308284358191826162974345402421515498440096672425859454435664092008410635207448947378286353259031319979754069799013490381921030535037841796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1926342124315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-272681131237 : Int) * (-272681131237 : Int) * (3710793979910426914219225 : Int) = (74354999332690017150169 : Int) * 1926342124315 * 1926342124315 := rfl
  have hBridge37 : (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogY) = N3.frac (74354999332690017150169) (3710793979910426914219225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G027082F02LogY ^ 2) = (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogY) := pow_two q11EdgeS000G027082F02LogY
  have hBridge39 : (q11EdgeS000G027082F02LogY ^ 2) = N3.frac (74354999332690017150169) (3710793979910426914219225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3710793979910426914219225 - (74354999332690017150169 : Int) * 1) * (3710793979910426914219225 : Int) = (3636438980577736897069056 : Int) * 1 * 3710793979910426914219225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G027082F02LogY ^ 2)) = N3.frac (3636438980577736897069056) (3710793979910426914219225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5029611980773359373308284358191826162974345402421515498440096672425859454435664092008410635207448947378286353259031319979754069799013490381921030535037841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3710793979910426914219225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4928831178201528075078953796070766640542138375621837386586441707848335394447221983415290045605160415315314973977447193031280534465023018880578512486400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3636438980577736897069056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (46080388444695778715579815345330337985662753080931452445830461233490604448932683677148767672045460339526636529985043274534695264661166219550497738997 : Int) * 3710793979910426914219225 * (4928831178201528075078953796070766640542138375621837386586441707848335394447221983415290045605160415315314973977447193031280534465023018880578512486400000000000 : Int) = (46080388444695778715579815345330337985662753080931452445830461233490604448932683677148767672045460339526636529985043274534695264661166219550497738997 : Int) * 5029611980773359373308284358191826162974345402421515498440096672425859454435664092008410635207448947378286353259031319979754069799013490381921030535037841796875 * (3636438980577736897069056 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G027082F02LogY) * q11EdgeS000G027082F02LogP6) / ((1 : Rat) - (q11EdgeS000G027082F02LogY ^ 2))) = N3.frac (46080388444695778715579815345330337985662753080931452445830461233490604448932683677148767672045460339526636529985043274534695264661166219550497738997) (4928831178201528075078953796070766640542138375621837386586441707848335394447221983415290045605160415315314973977447193031280534465023018880578512486400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4928831178201528075078953796070766640542138375621837386586441707848335394447221983415290045605160415315314973977447193031280534465023018880578512486400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2464415589100764037539476898035383320271069187810918693293220853924167697223610991707645022802580207657657486988723596515640267232511509440289256243200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (46080388444695778715579815345330337985662753080931452445830461233490604448932683677148767672045460339526636529985043274534695264661166219550497738997 : Int) * (2464415589100764037539476898035383320271069187810918693293220853924167697223610991707645022802580207657657486988723596515640267232511509440289256243200000000000 : Int) = (46080388444695778715579815345330337985662753080931452445830461233490604448932683677148767672045460339526636529985043274534695264661166219550497738997 : Int) * 1 * 4928831178201528075078953796070766640542138375621837386586441707848335394447221983415290045605160415315314973977447193031280534465023018880578512486400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G027082F02LogY) * q11EdgeS000G027082F02LogP6) / ((1 : Rat) - (q11EdgeS000G027082F02LogY ^ 2)))) = N3.frac (46080388444695778715579815345330337985662753080931452445830461233490604448932683677148767672045460339526636529985043274534695264661166219550497738997) (2464415589100764037539476898035383320271069187810918693293220853924167697223610991707645022802580207657657486988723596515640267232511509440289256243200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G027082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G027082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G027082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G027082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((206707624135 : Int) * 1099511627776 - (826830496539 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G027082F02LogUp - q11EdgeS000G027082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826830496539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (826830496539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (826830496539 : Int) = (1 : Int) * 1099511627776 * (826830496539 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G027082F02LogUp - q11EdgeS000G027082F02LogDown) / q11EdgeS000G027082F02LogDown) = N3.frac (1) (826830496539) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (134184648566391689304729523511515826557115114800978396908618979800746970853327545968072983631762782244980366482539082963477218652978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2464415589100764037539476898035383320271069187810918693293220853924167697223610991707645022802580207657657486988723596515640267232511509440289256243200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (602412699557964542509649908408649256066261357020446791693898430959240992654660464639646561129519606316316274597243545814934287545725035640959595970560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-38245533065188385336412585736142321466315514663387848926985586387912207388666822289174506045186182593599622617746257923769117488290066984 : Int) * 2464415589100764037539476898035383320271069187810918693293220853924167697223610991707645022802580207657657486988723596515640267232511509440289256243200000000000 - (46080388444695778715579815345330337985662753080931452445830461233490604448932683677148767672045460339526636529985043274534695264661166219550497738997 : Int) * 134184648566391689304729523511515826557115114800978396908618979800746970853327545968072983631762782244980366482539082963477218652978515625) * (602412699557964542509649908408649256066261357020446791693898430959240992654660464639646561129519606316316274597243545814934287545725035640959595970560000000000 : Int) = (-171700675654752713570956573228683572319645104317021033854601935000755711887904859437936031410698794609732109822279556978760841541613186245837635239506995143171 : Int) * 134184648566391689304729523511515826557115114800978396908618979800746970853327545968072983631762782244980366482539082963477218652978515625 * 2464415589100764037539476898035383320271069187810918693293220853924167697223610991707645022802580207657657486988723596515640267232511509440289256243200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082F02LogY) * q11EdgeS000G027082F02LogP6) / ((1 : Rat) - (q11EdgeS000G027082F02LogY ^ 2))))) = N3.frac (-171700675654752713570956573228683572319645104317021033854601935000755711887904859437936031410698794609732109822279556978760841541613186245837635239506995143171) (602412699557964542509649908408649256066261357020446791693898430959240992654660464639646561129519606316316274597243545814934287545725035640959595970560000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G027082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (602412699557964542509649908408649256066261357020446791693898430959240992654660464639646561129519606316316274597243545814934287545725035640959595970560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5882936519120747485445799886803215391272083564652800700135726864836337818893168599996548448530464905432776119113706502098967651813721051181246054400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-171700675654752713570956573228683572319645104317021033854601935000755711887904859437936031410698794609732109822279556978760841541613186245837635239506995143171 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 602412699557964542509649908408649256066261357020446791693898430959240992654660464639646561129519606316316274597243545814934287545725035640959595970560000000000) * (5882936519120747485445799886803215391272083564652800700135726864836337818893168599996548448530464905432776119113706502098967651813721051181246054400000000000000000000 : Int) = (18711939897517480074076042824084842415025622542252991652488140507631657670695344374138554778379309181059924449808927349319170376267352896488113477080669036948062774549 : Int) * 602412699557964542509649908408649256066261357020446791693898430959240992654660464639646561129519606316316274597243545814934287545725035640959595970560000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082F02LogY) * q11EdgeS000G027082F02LogP6) / ((1 : Rat) - (q11EdgeS000G027082F02LogY ^ 2))))) + ((q11EdgeS000G027082F02LogK : Rat) * L2.lo)) = N3.frac (18711939897517480074076042824084842415025622542252991652488140507631657670695344374138554778379309181059924449808927349319170376267352896488113477080669036948062774549) (5882936519120747485445799886803215391272083564652800700135726864836337818893168599996548448530464905432776119113706502098967651813721051181246054400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (134184648566391689304729523511515826557115114800978396908618979800746970853327545968072983631762782244980366482539082963477218652978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2464415589100764037539476898035383320271069187810918693293220853924167697223610991707645022802580207657657486988723596515640267232511509440289256243200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (27108571480108404412934245878389216522981761065920105626225429393165844669459720908784095250828382284234232356875959561672042939557626603843181818675200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-38245533065188385336412585736142321466315514663387848926985586387912207388666822289174506045186182593599622617746257923769117488290066984 : Int) * 2464415589100764037539476898035383320271069187810918693293220853924167697223610991707645022802580207657657486988723596515640267232511509440289256243200000000000 + (46080388444695778715579815345330337985662753080931452445830461233490604448932683677148767672045460339526636529985043274534695264661166219550497738997 : Int) * 134184648566391689304729523511515826557115114800978396908618979800746970853327545968072983631762782244980366482539082963477218652978515625) * (27108571480108404412934245878389216522981761065920105626225429393165844669459720908784095250828382284234232356875959561672042939557626603843181818675200000000000 : Int) = (-7726530403450103564909738663548004816786762258581365955676595121225736887818925376830602372584172868652944814532994060384566917332830085240147928947703831184761 : Int) * 134184648566391689304729523511515826557115114800978396908618979800746970853327545968072983631762782244980366482539082963477218652978515625 * 2464415589100764037539476898035383320271069187810918693293220853924167697223610991707645022802580207657657486988723596515640267232511509440289256243200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082F02LogY) * q11EdgeS000G027082F02LogP6) / ((1 : Rat) - (q11EdgeS000G027082F02LogY ^ 2))))) = N3.frac (-7726530403450103564909738663548004816786762258581365955676595121225736887818925376830602372584172868652944814532994060384566917332830085240147928947703831184761) (27108571480108404412934245878389216522981761065920105626225429393165844669459720908784095250828382284234232356875959561672042939557626603843181818675200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (27108571480108404412934245878389216522981761065920105626225429393165844669459720908784095250828382284234232356875959561672042939557626603843181818675200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826830496539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (27108571480108404412934245878389216522981761065920105626225429393165844669459720908784095250828382284234232356875959561672042939557626603843181818675200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7726530403450103564909738663548004816786762258581365955676595121225736887818925376830602372584172868652944814532994060384566917332830085240147928947703831184761 : Int) * 826830496539 + (1 : Int) * 27108571480108404412934245878389216522981761065920105626225429393165844669459720908784095250828382284234232356875959561672042939557626603843181818675200000000000) * (27108571480108404412934245878389216522981761065920105626225429393165844669459720908784095250828382284234232356875959561672042939557626603843181818675200000000000 : Int) = (-7726530403417317435716897812189284459433084118594921571296720261789646518751172539927570506403405003773182925448000061638705233201560941542763600550903831184761 : Int) * 27108571480108404412934245878389216522981761065920105626225429393165844669459720908784095250828382284234232356875959561672042939557626603843181818675200000000000 * 826830496539 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082F02LogY) * q11EdgeS000G027082F02LogP6) / ((1 : Rat) - (q11EdgeS000G027082F02LogY ^ 2))))) + ((q11EdgeS000G027082F02LogUp - q11EdgeS000G027082F02LogDown) / q11EdgeS000G027082F02LogDown)) = N3.frac (-7726530403417317435716897812189284459433084118594921571296720261789646518751172539927570506403405003773182925448000061638705233201560941542763600550903831184761) (27108571480108404412934245878389216522981761065920105626225429393165844669459720908784095250828382284234232356875959561672042939557626603843181818675200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G027082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (27108571480108404412934245878389216522981761065920105626225429393165844669459720908784095250828382284234232356875959561672042939557626603843181818675200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (52946428672086727369012198981228938521448752081875206301221541783527040370038517399968936036774184148894985072023358518890708866323489460631214489600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7726530403417317435716897812189284459433084118594921571296720261789646518751172539927570506403405003773182925448000061638705233201560941542763600550903831184761 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 27108571480108404412934245878389216522981761065920105626225429393165844669459720908784095250828382284234232356875959561672042939557626603843181818675200000000000) * (52946428672086727369012198981228938521448752081875206301221541783527040370038517399968936036774184148894985072023358518890708866323489460631214489600000000000000000000 : Int) = (168407459079701372766511906589619086260651729452665540174688724761212186700976211245655938572650773563540653042047381131815314241787840594424838090453949229558248387139 : Int) * 27108571480108404412934245878389216522981761065920105626225429393165844669459720908784095250828382284234232356875959561672042939557626603843181818675200000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082F02LogY) * q11EdgeS000G027082F02LogP6) / ((1 : Rat) - (q11EdgeS000G027082F02LogY ^ 2))))) + ((q11EdgeS000G027082F02LogUp - q11EdgeS000G027082F02LogDown) / q11EdgeS000G027082F02LogDown)) + ((q11EdgeS000G027082F02LogK : Rat) * L2.hi)) = N3.frac (168407459079701372766511906589619086260651729452665540174688724761212186700976211245655938572650773563540653042047381131815314241787840594424838090453949229558248387139) (52946428672086727369012198981228938521448752081875206301221541783527040370038517399968936036774184148894985072023358518890708866323489460631214489600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5882936519120747485445799886803215391272083564652800700135726864836337818893168599996548448530464905432776119113706502098967651813721051181246054400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497232279950 : Int) * 5882936519120747485445799886803215391272083564652800700135726864836337818893168599996548448530464905432776119113706502098967651813721051181246054400000000000000000000 ≤ (18711939897517480074076042824084842415025622542252991652488140507631657670695344374138554778379309181059924449808927349319170376267352896488113477080669036948062774549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 354639787150724437948221463869066582708767544351152119435682159268458148287629351144160565450272303054358395733884277798157668374303509115951997886788414201894273024 rfl
  have hInt115 : (18711939897517480074076042824084842415025622542252991652488140507631657670695344374138554778379309181059924449808927349319170376267352896488113477080669036948062774549 : Int) * 1099511627776 < ((3497232279950 : Int)+1) * 5882936519120747485445799886803215391272083564652800700135726864836337818893168599996548448530464905432776119113706502098967651813721051181246054400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5528296731970023047497578422934148808563316020301648580700044705567879670605539248852387883080192602378417723379822224300809983439417542065294056513211585798105726975 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082F02LogY) * q11EdgeS000G027082F02LogP6) / ((1 : Rat) - (q11EdgeS000G027082F02LogY ^ 2))))) + ((q11EdgeS000G027082F02LogK : Rat) * L2.lo))) = N3.frac (3497232279950) 1099511627776 := root129_rdn_cert (3497232279950 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (52946428672086727369012198981228938521448752081875206301221541783527040370038517399968936036774184148894985072023358518890708866323489460631214489600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497232279993 : Int)-1) * 52946428672086727369012198981228938521448752081875206301221541783527040370038517399968936036774184148894985072023358518890708866323489460631214489600000000000000000000 < (168407459079701372766511906589619086260651729452665540174688724761212186700976211245655938572650773563540653042047381131815314241787840594424838090453949229558248387139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26900805397022624052482082750723430850265227937945450004282805825141823411671662994125688148496941404507754258735412555517259391380586372474672076050777550528513572863 rfl
  have hInt119 : (168407459079701372766511906589619086260651729452665540174688724761212186700976211245655938572650773563540653042047381131815314241787840594424838090453949229558248387139 : Int) * 1099511627776 ≤ (3497232279993 : Int) * 52946428672086727369012198981228938521448752081875206301221541783527040370038517399968936036774184148894985072023358518890708866323489460631214489600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26045623275064103316530116230505507671183524143929756296938735958385216958366854405843247888277242744387230813287945963373449474942903088156542413549222449471486427136 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082F02LogY) * q11EdgeS000G027082F02LogP6) / ((1 : Rat) - (q11EdgeS000G027082F02LogY ^ 2))))) + ((q11EdgeS000G027082F02LogUp - q11EdgeS000G027082F02LogDown) / q11EdgeS000G027082F02LogDown)) + ((q11EdgeS000G027082F02LogK : Rat) * L2.hi))) = N3.frac (3497232279993) 1099511627776 := root129_rup_cert (3497232279993 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G027082F02LogPositive.lo = N3.frac (1748616139975) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G027082F02LogPositive.hi = N3.frac (3497232279993) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497232279950 : Int) * 549755813888 = (1748616139975 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082F02LogY) * q11EdgeS000G027082F02LogP6) / ((1 : Rat) - (q11EdgeS000G027082F02LogY ^ 2))))) + ((q11EdgeS000G027082F02LogK : Rat) * L2.lo))) = q11EdgeS000G027082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497232279993 : Int) * 1099511627776 = (3497232279993 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G027082F02LogY * q11EdgeS000G027082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082F02LogY) * q11EdgeS000G027082F02LogP6) / ((1 : Rat) - (q11EdgeS000G027082F02LogY ^ 2))))) + ((q11EdgeS000G027082F02LogUp - q11EdgeS000G027082F02LogDown) / q11EdgeS000G027082F02LogDown)) + ((q11EdgeS000G027082F02LogK : Rat) * L2.hi))) = q11EdgeS000G027082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G027082F02LogValue : QI := ⟨((1748616139975 : Rat) / 549755813888), ((3497232279993 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G027082F02LogValue_exact : logI q11EdgeS000G027082F02LogArgument = q11EdgeS000G027082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G027082F02LogArgument q11EdgeS000G027082F02LogK q11EdgeS000G027082F02LogPositive q11EdgeS000G027082F02LogValue q11EdgeS000G027082F02LogK_exact q11EdgeS000G027082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F02LogArgument = N3.frac (2352085639383708483014662848752611098423961) (97743186211170453044118890673624025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97743186211170453044118890673624025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97743186211170453044118890673624024999999 rfl
  have hInt7 : (0 : Int) * 97743186211170453044118890673624025000000 < (2352085639383708483014662848752611098423961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2352085639383708483014662848752611098423960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G027082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G027082F02LogPositive.lo = N3.frac (1748616139975) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G027082F02LogPositive.hi = N3.frac (3497232279993) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G027082F02LogValue.lo = N3.frac (1748616139975) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G027082F02LogValue.hi = N3.frac (3497232279993) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1748616139975 : Int) * 549755813888 = (1748616139975 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G027082F02LogPositive.lo = q11EdgeS000G027082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3497232279993 : Int) * 1099511627776 = (3497232279993 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G027082F02LogPositive.hi = q11EdgeS000G027082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G027082F02AtanMagnitude : Rat := ((1533576779623597158469 : Rat) / 15096369862500000000)
def q11EdgeS000G027082F02AtanReduced : Rat := ((15096369862500000000 : Rat) / 1533576779623597158469)
def q11EdgeS000G027082F02AtanRatio : Rat := ((15096369862500000000 : Rat) / 1533576779623597158469)
def q11EdgeS000G027082F02AtanDown : Rat := ((10823477781 : Rat) / 1099511627776)
def q11EdgeS000G027082F02AtanUp : Rat := ((5411738891 : Rat) / 549755813888)
def q11EdgeS000G027082F02AtanIndex : Nat := 0
theorem q11EdgeS000G027082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G027082F02AtanArgument = q11EdgeS000G027082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G027082F02AtanArgument = N3.frac (1533576779623597158469) (15096369862500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15096369862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15096369862499999999 rfl
  have hInt5 : (0 : Int) * 15096369862500000000 ≤ (1533576779623597158469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1533576779623597158469 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G027082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G027082F02AtanMagnitude = N3.frac (1533576779623597158469) (15096369862500000000) := rfl
  have hInt8 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1533576779623597158469 : Int) * 15096369862500000000 = (1533576779623597158469 : Int) * 15096369862500000000 := rfl
  have hBridge11 : q11EdgeS000G027082F02AtanArgument = q11EdgeS000G027082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G027082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G027082F02AtanMagnitude = q11EdgeS000G027082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G027082F02AtanMagnitude = N3.frac (1533576779623597158469) (15096369862500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15096369862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15096369862499999999 rfl
  have hInt5 : (1 : Int) * 15096369862500000000 < (1533576779623597158469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1518480409761097158468 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G027082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1533576779623597158469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1533576779623597158469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 15096369862500000000 * (1533576779623597158469 : Int) = (15096369862500000000 : Int) * 1 * (1533576779623597158469 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G027082F02AtanMagnitude) = N3.frac (15096369862500000000) (1533576779623597158469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G027082F02AtanReduced = N3.frac (15096369862500000000) (1533576779623597158469) := rfl
  have hInt14 : (1533576779623597158469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1533576779623597158469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (15096369862500000000 : Int) * 1533576779623597158469 = (15096369862500000000 : Int) * 1533576779623597158469 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G027082F02AtanMagnitude) = q11EdgeS000G027082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G027082F02AtanIndex_exact : atIdx q11EdgeS000G027082F02AtanReduced = q11EdgeS000G027082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G027082F02AtanReduced = N3.frac (15096369862500000000) (1533576779623597158469) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1533576779623597158469 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1533576779623597158468 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (15096369862500000000 : Int) * 8 < (1 : Int) * 1533576779623597158469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1412805820723597158468 rfl
  have hBridge13 : q11EdgeS000G027082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G027082F02AtanIndex]
theorem q11EdgeS000G027082F02AtanRatio_exact : (q11EdgeS000G027082F02AtanReduced - (q11EdgeS000G027082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G027082F02AtanReduced * ((q11EdgeS000G027082F02AtanIndex : Rat) / 4)) = q11EdgeS000G027082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G027082F02AtanReduced = N3.frac (15096369862500000000) (1533576779623597158469) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G027082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G027082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G027082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G027082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1533576779623597158469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1533576779623597158469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((15096369862500000000 : Int) * 1 - (0 : Int) * 1533576779623597158469) * (1533576779623597158469 : Int) = (15096369862500000000 : Int) * 1533576779623597158469 * 1 := rfl
  have hBridge16 : (q11EdgeS000G027082F02AtanReduced - ((q11EdgeS000G027082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (15096369862500000000) (1533576779623597158469) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1533576779623597158469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15096369862500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1533576779623597158469 * 1 := rfl
  have hBridge22 : (q11EdgeS000G027082F02AtanReduced * ((q11EdgeS000G027082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G027082F02AtanReduced * ((q11EdgeS000G027082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1533576779623597158469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1533576779623597158469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (15096369862500000000 : Int) * 1 * (1533576779623597158469 : Int) = (15096369862500000000 : Int) * 1533576779623597158469 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G027082F02AtanReduced - ((q11EdgeS000G027082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G027082F02AtanReduced * ((q11EdgeS000G027082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (15096369862500000000) (1533576779623597158469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G027082F02AtanRatio = N3.frac (15096369862500000000) (1533576779623597158469) := rfl
  have hInt35 : (1533576779623597158469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1533576779623597158469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (15096369862500000000 : Int) * 1533576779623597158469 = (15096369862500000000 : Int) * 1533576779623597158469 := rfl
  have hBridge38 : ((q11EdgeS000G027082F02AtanReduced - ((q11EdgeS000G027082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G027082F02AtanReduced * ((q11EdgeS000G027082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G027082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G027082F02AtanDown_exact : rdn q11EdgeS000G027082F02AtanRatio = q11EdgeS000G027082F02AtanDown := by
  have hBridge1 : q11EdgeS000G027082F02AtanRatio = N3.frac (15096369862500000000) (1533576779623597158469) := rfl
  have hInt2 : 0 < (1533576779623597158469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (10823477781 : Int) * 1533576779623597158469 ≤ (15096369862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1312386912816042522711 rfl
  have hInt4 : (15096369862500000000 : Int) * 1099511627776 < ((10823477781 : Int)+1) * 1533576779623597158469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221189866807554635757 rfl
  have hBridge5 : (rdn q11EdgeS000G027082F02AtanRatio) = N3.frac (10823477781) 1099511627776 := root129_rdn_cert (10823477781 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G027082F02AtanDown = N3.frac (10823477781) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10823477781 : Int) * 1099511627776 = (10823477781 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G027082F02AtanRatio) = q11EdgeS000G027082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G027082F02AtanUp_exact : rup q11EdgeS000G027082F02AtanRatio = q11EdgeS000G027082F02AtanUp := by
  have hBridge1 : q11EdgeS000G027082F02AtanRatio = N3.frac (15096369862500000000) (1533576779623597158469) := rfl
  have hInt2 : 0 < (1533576779623597158469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((10823477782 : Int)-1) * 1533576779623597158469 < (15096369862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1312386912816042522710 rfl
  have hInt4 : (15096369862500000000 : Int) * 1099511627776 ≤ (10823477782 : Int) * 1533576779623597158469 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 221189866807554635758 rfl
  have hBridge5 : (rup q11EdgeS000G027082F02AtanRatio) = N3.frac (10823477782) 1099511627776 := root129_rup_cert (10823477782 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G027082F02AtanUp = N3.frac (5411738891) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10823477782 : Int) * 549755813888 = (5411738891 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G027082F02AtanRatio) = q11EdgeS000G027082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G027082F02AtanH0 : Rat := ((994134092605636334523291270030789873245213157153936372534092386139468459711269585788287495063483438799599263196115616625557 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G027082F02AtanH1 : Rat := ((822307199292289769226105379446531223511088947476721253403416438626567683240619319476490854521831369 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G027082F02AtanH2 : Rat := ((136037808064360449959663497210006814892969137466411940944401284926899203877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G027082F02AtanH3 : Rat := ((16075306444590803156310762510176913851341428194775 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G027082F02AtanH4 : Rat := ((13297129686719438715612287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G027082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G027082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G027082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G027082F02AtanP1 : Rat := ((117147671275800683961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G027082F02AtanP2 : Rat := ((13723576885343056648542426935355402649521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G027082F02AtanP3 : Rat := ((1607685073692345013766795959954922720156503598945443369032681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G027082F02AtanP4 : Rat := ((188336562527922231809482526327798748358418405067639040296083421539556546761529441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G027082F02AtanP5 : Rat := ((22063189716235314685667588367770677333588873882020033129226919036195731436038541624547010390237995801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G027082F02AtanP6 : Rat := ((2584651296173160817477056353800214907442987064195426831872669952940558007228954263080337201636215876220342230485646047761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G027082F02AtanH6_exact : hsum (-q11EdgeS000G027082F02AtanDown ^ 2) 6 0 = q11EdgeS000G027082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G027082F02AtanDown = N3.frac (10823477781) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10823477781 : Int) * (10823477781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (117147671275800683961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanDown) = N3.frac (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F02AtanDown ^ 2) = (q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanDown) := pow_two q11EdgeS000G027082F02AtanDown
  have hBridge8 : (q11EdgeS000G027082F02AtanDown ^ 2) = N3.frac (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F02AtanDown ^ 2)) = N3.frac (-117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G027082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G027082F02AtanH5_exact : hsum (-q11EdgeS000G027082F02AtanDown ^ 2) 5 1 = q11EdgeS000G027082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G027082F02AtanDown = N3.frac (10823477781) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10823477781 : Int) * (10823477781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (117147671275800683961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanDown) = N3.frac (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F02AtanDown ^ 2) = (q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanDown) := pow_two q11EdgeS000G027082F02AtanDown
  have hBridge8 : (q11EdgeS000G027082F02AtanDown ^ 2) = N3.frac (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F02AtanDown ^ 2)) = N3.frac (-117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-117147671275800683961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G027082F02AtanDown ^ 2)) * q11EdgeS000G027082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G027082F02AtanDown ^ 2)) * q11EdgeS000G027082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G027082F02AtanDown ^ 2)) * q11EdgeS000G027082F02AtanH6)) = q11EdgeS000G027082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082F02AtanDown ^ 2) 5 0 q11EdgeS000G027082F02AtanH6 q11EdgeS000G027082F02AtanH5 q11EdgeS000G027082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_98e2f37c04e8b8bd : q11EdgeS000G027082F02AtanH4 = N3.frac (13297129686719438715612287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G027082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F02AtanH4_exact : hsum (-q11EdgeS000G027082F02AtanDown ^ 2) 4 2 = q11EdgeS000G027082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G027082F02AtanDown = N3.frac (10823477781) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10823477781 : Int) * (10823477781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (117147671275800683961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanDown) = N3.frac (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F02AtanDown ^ 2) = (q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanDown) := pow_two q11EdgeS000G027082F02AtanDown
  have hBridge8 : (q11EdgeS000G027082F02AtanDown ^ 2) = N3.frac (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F02AtanDown ^ 2)) = N3.frac (-117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F02AtanH4 = N3.frac (13297129686719438715612287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_98e2f37c04e8b8bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-117147671275800683961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-117147671275800683961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G027082F02AtanDown ^ 2)) * q11EdgeS000G027082F02AtanH5) = N3.frac (-117147671275800683961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-117147671275800683961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297129686719438715612287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G027082F02AtanDown ^ 2)) * q11EdgeS000G027082F02AtanH5)) = N3.frac (13297129686719438715612287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297129686719438715612287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297129686719438715612287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G027082F02AtanDown ^ 2)) * q11EdgeS000G027082F02AtanH5)) = q11EdgeS000G027082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082F02AtanDown ^ 2) 4 1 q11EdgeS000G027082F02AtanH5 q11EdgeS000G027082F02AtanH4 q11EdgeS000G027082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dc6f2fcbe7ab14f5 : q11EdgeS000G027082F02AtanH3 = N3.frac (16075306444590803156310762510176913851341428194775) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G027082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F02AtanH3_exact : hsum (-q11EdgeS000G027082F02AtanDown ^ 2) 3 3 = q11EdgeS000G027082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G027082F02AtanDown = N3.frac (10823477781) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10823477781 : Int) * (10823477781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (117147671275800683961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanDown) = N3.frac (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F02AtanDown ^ 2) = (q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanDown) := pow_two q11EdgeS000G027082F02AtanDown
  have hBridge8 : (q11EdgeS000G027082F02AtanDown ^ 2) = N3.frac (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F02AtanDown ^ 2)) = N3.frac (-117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F02AtanH3 = N3.frac (16075306444590803156310762510176913851341428194775) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dc6f2fcbe7ab14f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082F02AtanH4 = N3.frac (13297129686719438715612287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_98e2f37c04e8b8bd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-117147671275800683961 : Int) * (13297129686719438715612287 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-173080864161277704252949957457052124832825423 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082F02AtanDown ^ 2)) * q11EdgeS000G027082F02AtanH4) = N3.frac (-173080864161277704252949957457052124832825423) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-173080864161277704252949957457052124832825423 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16075306444590803156310762510176913851341428194775 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G027082F02AtanDown ^ 2)) * q11EdgeS000G027082F02AtanH4)) = N3.frac (16075306444590803156310762510176913851341428194775) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16075306444590803156310762510176913851341428194775 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16075306444590803156310762510176913851341428194775 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G027082F02AtanDown ^ 2)) * q11EdgeS000G027082F02AtanH4)) = q11EdgeS000G027082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082F02AtanDown ^ 2) 3 2 q11EdgeS000G027082F02AtanH4 q11EdgeS000G027082F02AtanH3 q11EdgeS000G027082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3a0c973bfd2ad533 : q11EdgeS000G027082F02AtanH2 = N3.frac (136037808064360449959663497210006814892969137466411940944401284926899203877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G027082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F02AtanH2_exact : hsum (-q11EdgeS000G027082F02AtanDown ^ 2) 2 4 = q11EdgeS000G027082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G027082F02AtanDown = N3.frac (10823477781) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10823477781 : Int) * (10823477781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (117147671275800683961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanDown) = N3.frac (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F02AtanDown ^ 2) = (q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanDown) := pow_two q11EdgeS000G027082F02AtanDown
  have hBridge8 : (q11EdgeS000G027082F02AtanDown ^ 2) = N3.frac (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F02AtanDown ^ 2)) = N3.frac (-117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F02AtanH2 = N3.frac (136037808064360449959663497210006814892969137466411940944401284926899203877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3a0c973bfd2ad533
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082F02AtanH3 = N3.frac (16075306444590803156310762510176913851341428194775) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dc6f2fcbe7ab14f5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-117147671275800683961 : Int) * (16075306444590803156310762510176913851341428194775 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-1883184715028683650082069439582165149424518602143766192478514526503775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082F02AtanDown ^ 2)) * q11EdgeS000G027082F02AtanH3) = N3.frac (-1883184715028683650082069439582165149424518602143766192478514526503775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-1883184715028683650082069439582165149424518602143766192478514526503775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136037808064360449959663497210006814892969137466411940944401284926899203877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G027082F02AtanDown ^ 2)) * q11EdgeS000G027082F02AtanH3)) = N3.frac (136037808064360449959663497210006814892969137466411940944401284926899203877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136037808064360449959663497210006814892969137466411940944401284926899203877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136037808064360449959663497210006814892969137466411940944401284926899203877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G027082F02AtanDown ^ 2)) * q11EdgeS000G027082F02AtanH3)) = q11EdgeS000G027082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082F02AtanDown ^ 2) 2 3 q11EdgeS000G027082F02AtanH3 q11EdgeS000G027082F02AtanH2 q11EdgeS000G027082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_62443930a7cef4ee : q11EdgeS000G027082F02AtanH1 = N3.frac (822307199292289769226105379446531223511088947476721253403416438626567683240619319476490854521831369) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G027082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F02AtanH1_exact : hsum (-q11EdgeS000G027082F02AtanDown ^ 2) 1 5 = q11EdgeS000G027082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G027082F02AtanDown = N3.frac (10823477781) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10823477781 : Int) * (10823477781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (117147671275800683961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanDown) = N3.frac (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F02AtanDown ^ 2) = (q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanDown) := pow_two q11EdgeS000G027082F02AtanDown
  have hBridge8 : (q11EdgeS000G027082F02AtanDown ^ 2) = N3.frac (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F02AtanDown ^ 2)) = N3.frac (-117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F02AtanH1 = N3.frac (822307199292289769226105379446531223511088947476721253403416438626567683240619319476490854521831369) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_62443930a7cef4ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082F02AtanH2 = N3.frac (136037808064360449959663497210006814892969137466411940944401284926899203877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3a0c973bfd2ad533
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-117147671275800683961 : Int) * (136037808064360449959663497210006814892969137466411940944401284926899203877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-15936512420204165325992476248780203650764543530021008731526794995637061642430760783182982916797 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082F02AtanDown ^ 2)) * q11EdgeS000G027082F02AtanH2) = N3.frac (-15936512420204165325992476248780203650764543530021008731526794995637061642430760783182982916797) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-15936512420204165325992476248780203650764543530021008731526794995637061642430760783182982916797 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822307199292289769226105379446531223511088947476721253403416438626567683240619319476490854521831369 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G027082F02AtanDown ^ 2)) * q11EdgeS000G027082F02AtanH2)) = N3.frac (822307199292289769226105379446531223511088947476721253403416438626567683240619319476490854521831369) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822307199292289769226105379446531223511088947476721253403416438626567683240619319476490854521831369 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822307199292289769226105379446531223511088947476721253403416438626567683240619319476490854521831369 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G027082F02AtanDown ^ 2)) * q11EdgeS000G027082F02AtanH2)) = q11EdgeS000G027082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082F02AtanDown ^ 2) 1 4 q11EdgeS000G027082F02AtanH2 q11EdgeS000G027082F02AtanH1 q11EdgeS000G027082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_39cb49b1b990d71f : q11EdgeS000G027082F02AtanH0 = N3.frac (994134092605636334523291270030789873245213157153936372534092386139468459711269585788287495063483438799599263196115616625557) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G027082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F02AtanH0_exact : hsum (-q11EdgeS000G027082F02AtanDown ^ 2) 0 6 = q11EdgeS000G027082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G027082F02AtanDown = N3.frac (10823477781) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10823477781 : Int) * (10823477781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (117147671275800683961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanDown) = N3.frac (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F02AtanDown ^ 2) = (q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanDown) := pow_two q11EdgeS000G027082F02AtanDown
  have hBridge8 : (q11EdgeS000G027082F02AtanDown ^ 2) = N3.frac (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F02AtanDown ^ 2)) = N3.frac (-117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F02AtanH0 = N3.frac (994134092605636334523291270030789873245213157153936372534092386139468459711269585788287495063483438799599263196115616625557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_39cb49b1b990d71f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082F02AtanH1 = N3.frac (822307199292289769226105379446531223511088947476721253403416438626567683240619319476490854521831369) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_62443930a7cef4ee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-117147671275800683961 : Int) * (822307199292289769226105379446531223511088947476721253403416438626567683240619319476490854521831369 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-32110457823472494237611190369698371723573085314679905711466128680874765214274144125965949369626303223458013392168324203 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082F02AtanDown ^ 2)) * q11EdgeS000G027082F02AtanH1) = N3.frac (-32110457823472494237611190369698371723573085314679905711466128680874765214274144125965949369626303223458013392168324203) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-32110457823472494237611190369698371723573085314679905711466128680874765214274144125965949369626303223458013392168324203 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994134092605636334523291270030789873245213157153936372534092386139468459711269585788287495063483438799599263196115616625557 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G027082F02AtanDown ^ 2)) * q11EdgeS000G027082F02AtanH1)) = N3.frac (994134092605636334523291270030789873245213157153936372534092386139468459711269585788287495063483438799599263196115616625557) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994134092605636334523291270030789873245213157153936372534092386139468459711269585788287495063483438799599263196115616625557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994134092605636334523291270030789873245213157153936372534092386139468459711269585788287495063483438799599263196115616625557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G027082F02AtanDown ^ 2)) * q11EdgeS000G027082F02AtanH1)) = q11EdgeS000G027082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082F02AtanDown ^ 2) 0 5 q11EdgeS000G027082F02AtanH1 q11EdgeS000G027082F02AtanH0 q11EdgeS000G027082F02AtanH1_exact hBridge33
theorem q11EdgeS000G027082F02AtanP0_exact : (q11EdgeS000G027082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G027082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G027082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G027082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7cb4fecc51bfe7ba : q11EdgeS000G027082F02AtanP1 = N3.frac (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G027082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F02AtanP1_exact : (q11EdgeS000G027082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G027082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G027082F02AtanP1 = N3.frac (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7cb4fecc51bfe7ba
  have hBridge2 : q11EdgeS000G027082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G027082F02AtanDown = N3.frac (10823477781) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10823477781 : Int) * (10823477781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (117147671275800683961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanDown) = N3.frac (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F02AtanDown ^ 2) = (q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanDown) := pow_two q11EdgeS000G027082F02AtanDown
  have hBridge10 : (q11EdgeS000G027082F02AtanDown ^ 2) = N3.frac (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (117147671275800683961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (117147671275800683961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F02AtanP0 * (q11EdgeS000G027082F02AtanDown ^ 2)) = N3.frac (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (117147671275800683961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (117147671275800683961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082F02AtanP0 * (q11EdgeS000G027082F02AtanDown ^ 2)) = q11EdgeS000G027082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F02AtanDown ^ 2) 0 q11EdgeS000G027082F02AtanP0 q11EdgeS000G027082F02AtanP1 q11EdgeS000G027082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a5ca1030dfc206b1 : q11EdgeS000G027082F02AtanP2 = N3.frac (13723576885343056648542426935355402649521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G027082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F02AtanP2_exact : (q11EdgeS000G027082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G027082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G027082F02AtanP2 = N3.frac (13723576885343056648542426935355402649521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a5ca1030dfc206b1
  have hBridge2 : q11EdgeS000G027082F02AtanP1 = N3.frac (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7cb4fecc51bfe7ba
  have hBridge3 : q11EdgeS000G027082F02AtanDown = N3.frac (10823477781) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10823477781 : Int) * (10823477781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (117147671275800683961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanDown) = N3.frac (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F02AtanDown ^ 2) = (q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanDown) := pow_two q11EdgeS000G027082F02AtanDown
  have hBridge10 : (q11EdgeS000G027082F02AtanDown ^ 2) = N3.frac (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (117147671275800683961 : Int) * (117147671275800683961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (13723576885343056648542426935355402649521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F02AtanP1 * (q11EdgeS000G027082F02AtanDown ^ 2)) = N3.frac (13723576885343056648542426935355402649521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13723576885343056648542426935355402649521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (13723576885343056648542426935355402649521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082F02AtanP1 * (q11EdgeS000G027082F02AtanDown ^ 2)) = q11EdgeS000G027082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F02AtanDown ^ 2) 1 q11EdgeS000G027082F02AtanP1 q11EdgeS000G027082F02AtanP2 q11EdgeS000G027082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_923aee0e51a7fcc7 : q11EdgeS000G027082F02AtanP3 = N3.frac (1607685073692345013766795959954922720156503598945443369032681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G027082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F02AtanP3_exact : (q11EdgeS000G027082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G027082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G027082F02AtanP3 = N3.frac (1607685073692345013766795959954922720156503598945443369032681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_923aee0e51a7fcc7
  have hBridge2 : q11EdgeS000G027082F02AtanP2 = N3.frac (13723576885343056648542426935355402649521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a5ca1030dfc206b1
  have hBridge3 : q11EdgeS000G027082F02AtanDown = N3.frac (10823477781) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10823477781 : Int) * (10823477781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (117147671275800683961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanDown) = N3.frac (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F02AtanDown ^ 2) = (q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanDown) := pow_two q11EdgeS000G027082F02AtanDown
  have hBridge10 : (q11EdgeS000G027082F02AtanDown ^ 2) = N3.frac (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13723576885343056648542426935355402649521 : Int) * (117147671275800683961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1607685073692345013766795959954922720156503598945443369032681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F02AtanP2 * (q11EdgeS000G027082F02AtanDown ^ 2)) = N3.frac (1607685073692345013766795959954922720156503598945443369032681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1607685073692345013766795959954922720156503598945443369032681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1607685073692345013766795959954922720156503598945443369032681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082F02AtanP2 * (q11EdgeS000G027082F02AtanDown ^ 2)) = q11EdgeS000G027082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F02AtanDown ^ 2) 2 q11EdgeS000G027082F02AtanP2 q11EdgeS000G027082F02AtanP3 q11EdgeS000G027082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ef82bdea62406c5a : q11EdgeS000G027082F02AtanP4 = N3.frac (188336562527922231809482526327798748358418405067639040296083421539556546761529441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G027082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F02AtanP4_exact : (q11EdgeS000G027082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G027082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G027082F02AtanP4 = N3.frac (188336562527922231809482526327798748358418405067639040296083421539556546761529441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ef82bdea62406c5a
  have hBridge2 : q11EdgeS000G027082F02AtanP3 = N3.frac (1607685073692345013766795959954922720156503598945443369032681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_923aee0e51a7fcc7
  have hBridge3 : q11EdgeS000G027082F02AtanDown = N3.frac (10823477781) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10823477781 : Int) * (10823477781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (117147671275800683961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanDown) = N3.frac (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F02AtanDown ^ 2) = (q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanDown) := pow_two q11EdgeS000G027082F02AtanDown
  have hBridge10 : (q11EdgeS000G027082F02AtanDown ^ 2) = N3.frac (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1607685073692345013766795959954922720156503598945443369032681 : Int) * (117147671275800683961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (188336562527922231809482526327798748358418405067639040296083421539556546761529441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F02AtanP3 * (q11EdgeS000G027082F02AtanDown ^ 2)) = N3.frac (188336562527922231809482526327798748358418405067639040296083421539556546761529441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (188336562527922231809482526327798748358418405067639040296083421539556546761529441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (188336562527922231809482526327798748358418405067639040296083421539556546761529441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082F02AtanP3 * (q11EdgeS000G027082F02AtanDown ^ 2)) = q11EdgeS000G027082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F02AtanDown ^ 2) 3 q11EdgeS000G027082F02AtanP3 q11EdgeS000G027082F02AtanP4 q11EdgeS000G027082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_79504abad27273e3 : q11EdgeS000G027082F02AtanP5 = N3.frac (22063189716235314685667588367770677333588873882020033129226919036195731436038541624547010390237995801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G027082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F02AtanP5_exact : (q11EdgeS000G027082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G027082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G027082F02AtanP5 = N3.frac (22063189716235314685667588367770677333588873882020033129226919036195731436038541624547010390237995801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_79504abad27273e3
  have hBridge2 : q11EdgeS000G027082F02AtanP4 = N3.frac (188336562527922231809482526327798748358418405067639040296083421539556546761529441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ef82bdea62406c5a
  have hBridge3 : q11EdgeS000G027082F02AtanDown = N3.frac (10823477781) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10823477781 : Int) * (10823477781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (117147671275800683961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanDown) = N3.frac (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F02AtanDown ^ 2) = (q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanDown) := pow_two q11EdgeS000G027082F02AtanDown
  have hBridge10 : (q11EdgeS000G027082F02AtanDown ^ 2) = N3.frac (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (188336562527922231809482526327798748358418405067639040296083421539556546761529441 : Int) * (117147671275800683961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (22063189716235314685667588367770677333588873882020033129226919036195731436038541624547010390237995801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F02AtanP4 * (q11EdgeS000G027082F02AtanDown ^ 2)) = N3.frac (22063189716235314685667588367770677333588873882020033129226919036195731436038541624547010390237995801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22063189716235314685667588367770677333588873882020033129226919036195731436038541624547010390237995801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (22063189716235314685667588367770677333588873882020033129226919036195731436038541624547010390237995801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082F02AtanP4 * (q11EdgeS000G027082F02AtanDown ^ 2)) = q11EdgeS000G027082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F02AtanDown ^ 2) 4 q11EdgeS000G027082F02AtanP4 q11EdgeS000G027082F02AtanP5 q11EdgeS000G027082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_52af7696daa8bdd1 : q11EdgeS000G027082F02AtanP6 = N3.frac (2584651296173160817477056353800214907442987064195426831872669952940558007228954263080337201636215876220342230485646047761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G027082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F02AtanP6_exact : (q11EdgeS000G027082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G027082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G027082F02AtanP6 = N3.frac (2584651296173160817477056353800214907442987064195426831872669952940558007228954263080337201636215876220342230485646047761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_52af7696daa8bdd1
  have hBridge2 : q11EdgeS000G027082F02AtanP5 = N3.frac (22063189716235314685667588367770677333588873882020033129226919036195731436038541624547010390237995801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_79504abad27273e3
  have hBridge3 : q11EdgeS000G027082F02AtanDown = N3.frac (10823477781) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10823477781 : Int) * (10823477781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (117147671275800683961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanDown) = N3.frac (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F02AtanDown ^ 2) = (q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanDown) := pow_two q11EdgeS000G027082F02AtanDown
  have hBridge10 : (q11EdgeS000G027082F02AtanDown ^ 2) = N3.frac (117147671275800683961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22063189716235314685667588367770677333588873882020033129226919036195731436038541624547010390237995801 : Int) * (117147671275800683961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2584651296173160817477056353800214907442987064195426831872669952940558007228954263080337201636215876220342230485646047761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F02AtanP5 * (q11EdgeS000G027082F02AtanDown ^ 2)) = N3.frac (2584651296173160817477056353800214907442987064195426831872669952940558007228954263080337201636215876220342230485646047761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2584651296173160817477056353800214907442987064195426831872669952940558007228954263080337201636215876220342230485646047761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2584651296173160817477056353800214907442987064195426831872669952940558007228954263080337201636215876220342230485646047761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082F02AtanP5 * (q11EdgeS000G027082F02AtanDown ^ 2)) = q11EdgeS000G027082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F02AtanDown ^ 2) 5 q11EdgeS000G027082F02AtanP5 q11EdgeS000G027082F02AtanP6 q11EdgeS000G027082F02AtanP5_exact hBridge19
def q11EdgeS000G027082F02AtanSeries : QI := ⟨((169104359183109970954413250990190566212523805272962115205881802283030758813254860567774250329337311548532492695193459876195588357130546085233286662118074915611 : Rat) / (5005 * 2 ^ 520)), ((169104359198734322448744813648940684685192058740325109343875724968370189860189522691067886992842251432217631673597299987378752021268964949083669306245246969061 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G027082F02AtanShifted : QI := ⟨((169104359183109970954413250990190566212523805272962115205881802283030758813254860567774250329337311548532492695193459876195588357130546085233286662118074915611 : Rat) / (5005 * 2 ^ 520)), ((169104359198734322448744813648940684685192058740325109343875724968370189860189522691067886992842251432217631673597299987378752021268964949083669306245246969061 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G027082F02AtanPositive : QI := ⟨((511471767615918755820368983367253228000144197452019399514818214596674877467520123580588457148272176386165571657631921478603355259593581585765922174043176892557015804567437423 : Rat) / (95462799072265625 * 2 ^ 520)), ((511471767616216766676620267840312584165674960834280083085090235544672591319105185343519379575368888712899516864887862683253024597065053812863240280102701935265504889364201361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G027082F02AtanValue : QI := ⟨((1716285697983 : Rat) / 1099511627776), ((1716285697985 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_11fa8bfb4a10ec17 : q11EdgeS000G027082F02AtanSeries.lo = N3.frac (169104359183109970954413250990190566212523805272962115205881802283030758813254860567774250329337311548532492695193459876195588357130546085233286662118074915611) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf0ecec7dfd1f58b : q11EdgeS000G027082F02AtanSeries.hi = N3.frac (169104359198734322448744813648940684685192058740325109343875724968370189860189522691067886992842251432217631673597299987378752021268964949083669306245246969061) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F02AtanSeries_exact : atser q11EdgeS000G027082F02AtanRatio = q11EdgeS000G027082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G027082F02AtanRatio q11EdgeS000G027082F02AtanDown q11EdgeS000G027082F02AtanUp q11EdgeS000G027082F02AtanH0 q11EdgeS000G027082F02AtanP6 q11EdgeS000G027082F02AtanSeries
    q11EdgeS000G027082F02AtanDown_exact q11EdgeS000G027082F02AtanUp_exact q11EdgeS000G027082F02AtanH0_exact q11EdgeS000G027082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F02AtanDown = N3.frac (10823477781) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G027082F02AtanUp = N3.frac (5411738891) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G027082F02AtanH0 = N3.frac (994134092605636334523291270030789873245213157153936372534092386139468459711269585788287495063483438799599263196115616625557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_39cb49b1b990d71f
  have hBridge7 : q11EdgeS000G027082F02AtanP6 = N3.frac (2584651296173160817477056353800214907442987064195426831872669952940558007228954263080337201636215876220342230485646047761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_52af7696daa8bdd1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (10823477781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10823477781 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G027082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (10823477781 : Int) * (994134092605636334523291270030789873245213157153936372534092386139468459711269585788287495063483438799599263196115616625557 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (10759988262651701262079126288169525378949370971064491524810487606381809240835220037080603072859760184308935936907128422053830386249017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanH0) = N3.frac (10759988262651701262079126288169525378949370971064491524810487606381809240835220037080603072859760184308935936907128422053830386249017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10823477781 : Int) * (2584651296173160817477056353800214907442987064195426831872669952940558007228954263080337201636215876220342230485646047761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (27974915875763056436502715922641500963734142013589622956585065856798445204984223846315258319897299381190320391877370837371648298341 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanP6) = N3.frac (27974915875763056436502715922641500963734142013589622956585065856798445204984223846315258319897299381190320391877370837371648298341) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (27974915875763056436502715922641500963734142013589622956585065856798445204984223846315258319897299381190320391877370837371648298341 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (27974915875763056436502715922641500963734142013589622956585065856798445204984223846315258319897299381190320391877370837371648298341 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanP6) / (13 : Rat)) = N3.frac (27974915875763056436502715922641500963734142013589622956585065856798445204984223846315258319897299381190320391877370837371648298341) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((10759988262651701262079126288169525378949370971064491524810487606381809240835220037080603072859760184308935936907128422053830386249017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (27974915875763056436502715922641500963734142013589622956585065856798445204984223846315258319897299381190320391877370837371648298341 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (169104359183109970954413250990190566212523805272962115205881802283030758813254860567774250329337311548532492695193459876195588357130546085233286662118074915611 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanH0) - ((q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanP6) / (13 : Rat))) = N3.frac (169104359183109970954413250990190566212523805272962115205881802283030758813254860567774250329337311548532492695193459876195588357130546085233286662118074915611) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((10759988262651701262079126288169525378949370971064491524810487606381809240835220037080603072859760184308935936907128422053830386249017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (27974915875763056436502715922641500963734142013589622956585065856798445204984223846315258319897299381190320391877370837371648298341 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (169104359183109970954413272530875790550077261380053375639837544358320109277264537138274960064140119386384854357942366197116111873677247830808831438287264638181 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanH0) + ((q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanP6) / (13 : Rat))) = N3.frac (169104359183109970954413272530875790550077261380053375639837544358320109277264537138274960064140119386384854357942366197116111873677247830808831438287264638181) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5411738891 : Int) * 1099511627776 - (10823477781 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G027082F02AtanUp - q11EdgeS000G027082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((169104359183109970954413272530875790550077261380053375639837544358320109277264537138274960064140119386384854357942366197116111873677247830808831438287264638181 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (169104359198734322448744813648940684685192058740325109343875724968370189860189522691067886992842251432217631673597299987378752021268964949083669306245246969061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanH0) + ((q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G027082F02AtanUp - q11EdgeS000G027082F02AtanDown)) = N3.frac (169104359198734322448744813648940684685192058740325109343875724968370189860189522691067886992842251432217631673597299987378752021268964949083669306245246969061) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G027082F02AtanSeries.lo = N3.frac (169104359183109970954413250990190566212523805272962115205881802283030758813254860567774250329337311548532492695193459876195588357130546085233286662118074915611) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11fa8bfb4a10ec17
  have hBridge52 : q11EdgeS000G027082F02AtanSeries.hi = N3.frac (169104359198734322448744813648940684685192058740325109343875724968370189860189522691067886992842251432217631673597299987378752021268964949083669306245246969061) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf0ecec7dfd1f58b
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (169104359183109970954413250990190566212523805272962115205881802283030758813254860567774250329337311548532492695193459876195588357130546085233286662118074915611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (169104359183109970954413250990190566212523805272962115205881802283030758813254860567774250329337311548532492695193459876195588357130546085233286662118074915611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanH0) - ((q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanP6) / (13 : Rat))) = q11EdgeS000G027082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (169104359198734322448744813648940684685192058740325109343875724968370189860189522691067886992842251432217631673597299987378752021268964949083669306245246969061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (169104359198734322448744813648940684685192058740325109343875724968370189860189522691067886992842251432217631673597299987378752021268964949083669306245246969061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanH0) + ((q11EdgeS000G027082F02AtanDown * q11EdgeS000G027082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G027082F02AtanUp - q11EdgeS000G027082F02AtanDown)) = q11EdgeS000G027082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8e5bf61bb27b429a : q11EdgeS000G027082F02AtanShifted.lo = N3.frac (169104359183109970954413250990190566212523805272962115205881802283030758813254860567774250329337311548532492695193459876195588357130546085233286662118074915611) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c6177cf962eca137 : q11EdgeS000G027082F02AtanShifted.hi = N3.frac (169104359198734322448744813648940684685192058740325109343875724968370189860189522691067886992842251432217631673597299987378752021268964949083669306245246969061) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F02AtanShifted_exact : atanS q11EdgeS000G027082F02AtanReduced = q11EdgeS000G027082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G027082F02AtanReduced q11EdgeS000G027082F02AtanRatio q11EdgeS000G027082F02AtanIndex q11EdgeS000G027082F02AtanSeries q11EdgeS000G027082F02AtanShifted
    q11EdgeS000G027082F02AtanIndex_exact q11EdgeS000G027082F02AtanRatio_exact q11EdgeS000G027082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F02AtanSeries.lo = N3.frac (169104359183109970954413250990190566212523805272962115205881802283030758813254860567774250329337311548532492695193459876195588357130546085233286662118074915611) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11fa8bfb4a10ec17
  have hBridge5 : q11EdgeS000G027082F02AtanSeries.hi = N3.frac (169104359198734322448744813648940684685192058740325109343875724968370189860189522691067886992842251432217631673597299987378752021268964949083669306245246969061) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf0ecec7dfd1f58b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (169104359183109970954413250990190566212523805272962115205881802283030758813254860567774250329337311548532492695193459876195588357130546085233286662118074915611 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (169104359183109970954413250990190566212523805272962115205881802283030758813254860567774250329337311548532492695193459876195588357130546085233286662118074915611 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G027082F02AtanSeries.lo) = N3.frac (169104359183109970954413250990190566212523805272962115205881802283030758813254860567774250329337311548532492695193459876195588357130546085233286662118074915611) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (169104359198734322448744813648940684685192058740325109343875724968370189860189522691067886992842251432217631673597299987378752021268964949083669306245246969061 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (169104359198734322448744813648940684685192058740325109343875724968370189860189522691067886992842251432217631673597299987378752021268964949083669306245246969061 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G027082F02AtanSeries.hi) = N3.frac (169104359198734322448744813648940684685192058740325109343875724968370189860189522691067886992842251432217631673597299987378752021268964949083669306245246969061) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G027082F02AtanShifted.lo = N3.frac (169104359183109970954413250990190566212523805272962115205881802283030758813254860567774250329337311548532492695193459876195588357130546085233286662118074915611) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e5bf61bb27b429a
  have hBridge17 : q11EdgeS000G027082F02AtanShifted.hi = N3.frac (169104359198734322448744813648940684685192058740325109343875724968370189860189522691067886992842251432217631673597299987378752021268964949083669306245246969061) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6177cf962eca137
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (169104359183109970954413250990190566212523805272962115205881802283030758813254860567774250329337311548532492695193459876195588357130546085233286662118074915611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (169104359183109970954413250990190566212523805272962115205881802283030758813254860567774250329337311548532492695193459876195588357130546085233286662118074915611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G027082F02AtanSeries.lo) = q11EdgeS000G027082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (169104359198734322448744813648940684685192058740325109343875724968370189860189522691067886992842251432217631673597299987378752021268964949083669306245246969061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (169104359198734322448744813648940684685192058740325109343875724968370189860189522691067886992842251432217631673597299987378752021268964949083669306245246969061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G027082F02AtanSeries.hi) = q11EdgeS000G027082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G027082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_db4c69197fcea2d1 : q11EdgeS000G027082F02AtanPositive.lo = N3.frac (511471767615918755820368983367253228000144197452019399514818214596674877467520123580588457148272176386165571657631921478603355259593581585765922174043176892557015804567437423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_77deb52129a61fea : q11EdgeS000G027082F02AtanPositive.hi = N3.frac (511471767616216766676620267840312584165674960834280083085090235544672591319105185343519379575368888712899516864887862683253024597065053812863240280102701935265504889364201361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F02AtanPositive_exact : atanP q11EdgeS000G027082F02AtanMagnitude = q11EdgeS000G027082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G027082F02AtanMagnitude q11EdgeS000G027082F02AtanReduced q11EdgeS000G027082F02AtanShifted q11EdgeS000G027082F02AtanPositive
    q11EdgeS000G027082F02AtanReduced_exact q11EdgeS000G027082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F02AtanMagnitude = N3.frac (1533576779623597158469) (15096369862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15096369862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15096369862499999999 rfl
  have hInt7 : (1 : Int) * 15096369862500000000 < (1533576779623597158469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1518480409761097158468 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G027082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G027082F02AtanShifted.lo = N3.frac (169104359183109970954413250990190566212523805272962115205881802283030758813254860567774250329337311548532492695193459876195588357130546085233286662118074915611) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e5bf61bb27b429a
  have hBridge24 : q11EdgeS000G027082F02AtanShifted.hi = N3.frac (169104359198734322448744813648940684685192058740325109343875724968370189860189522691067886992842251432217631673597299987378752021268964949083669306245246969061) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6177cf962eca137
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (169104359198734322448744813648940684685192058740325109343875724968370189860189522691067886992842251432217631673597299987378752021268964949083669306245246969061 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (511471767615918755820368983367253228000144197452019399514818214596674877467520123580588457148272176386165571657631921478603355259593581585765922174043176892557015804567437423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G027082F02AtanShifted.hi) = N3.frac (511471767615918755820368983367253228000144197452019399514818214596674877467520123580588457148272176386165571657631921478603355259593581585765922174043176892557015804567437423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (169104359183109970954413250990190566212523805272962115205881802283030758813254860567774250329337311548532492695193459876195588357130546085233286662118074915611 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (511471767616216766676620267840312584165674960834280083085090235544672591319105185343519379575368888712899516864887862683253024597065053812863240280102701935265504889364201361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G027082F02AtanShifted.lo) = N3.frac (511471767616216766676620267840312584165674960834280083085090235544672591319105185343519379575368888712899516864887862683253024597065053812863240280102701935265504889364201361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G027082F02AtanPositive.lo = N3.frac (511471767615918755820368983367253228000144197452019399514818214596674877467520123580588457148272176386165571657631921478603355259593581585765922174043176892557015804567437423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db4c69197fcea2d1
  have hBridge46 : q11EdgeS000G027082F02AtanPositive.hi = N3.frac (511471767616216766676620267840312584165674960834280083085090235544672591319105185343519379575368888712899516864887862683253024597065053812863240280102701935265504889364201361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77deb52129a61fea
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (511471767615918755820368983367253228000144197452019399514818214596674877467520123580588457148272176386165571657631921478603355259593581585765922174043176892557015804567437423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (511471767615918755820368983367253228000144197452019399514818214596674877467520123580588457148272176386165571657631921478603355259593581585765922174043176892557015804567437423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G027082F02AtanShifted.hi) = q11EdgeS000G027082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (511471767616216766676620267840312584165674960834280083085090235544672591319105185343519379575368888712899516864887862683253024597065053812863240280102701935265504889364201361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (511471767616216766676620267840312584165674960834280083085090235544672591319105185343519379575368888712899516864887862683253024597065053812863240280102701935265504889364201361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G027082F02AtanShifted.lo) = q11EdgeS000G027082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G027082F02AtanValue_exact : atanI q11EdgeS000G027082F02AtanArgument = q11EdgeS000G027082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G027082F02AtanArgument q11EdgeS000G027082F02AtanMagnitude q11EdgeS000G027082F02AtanPositive q11EdgeS000G027082F02AtanValue
    q11EdgeS000G027082F02AtanMagnitude_exact q11EdgeS000G027082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F02AtanArgument = N3.frac (1533576779623597158469) (15096369862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15096369862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15096369862499999999 rfl
  have hInt7 : (0 : Int) * 15096369862500000000 ≤ (1533576779623597158469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1533576779623597158469 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G027082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G027082F02AtanPositive.lo = N3.frac (511471767615918755820368983367253228000144197452019399514818214596674877467520123580588457148272176386165571657631921478603355259593581585765922174043176892557015804567437423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db4c69197fcea2d1
  have hBridge10 : q11EdgeS000G027082F02AtanPositive.hi = N3.frac (511471767616216766676620267840312584165674960834280083085090235544672591319105185343519379575368888712899516864887862683253024597065053812863240280102701935265504889364201361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77deb52129a61fea
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1716285697983 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (511471767615918755820368983367253228000144197452019399514818214596674877467520123580588457148272176386165571657631921478603355259593581585765922174043176892557015804567437423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19779274929923721853255137223124285480185401836189234659977583682531964515011580196129490689282441479935182128362110558886852493397664626646356841270245368901416527748661248 rfl
  have hInt13 : (511471767615918755820368983367253228000144197452019399514818214596674877467520123580588457148272176386165571657631921478603355259593581585765922174043176892557015804567437423 : Int) * 1099511627776 < ((1716285697983 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 307887124920480079335065151429318389656700466972721550767299882263891028505096342747685845552540564650868574952806652549135794886845463217991828770426292231098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G027082F02AtanPositive.lo) = N3.frac (1716285697983) 1099511627776 := root129_rdn_cert (1716285697983 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1716285697985 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (511471767616216766676620267840312584165674960834280083085090235544672591319105185343519379575368888712899516864887862683253024597065053812863240280102701935265504889364201361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19779276731289256929261964799952959776639048143527484874837122619062708180578391714605014592703891853505025218501620514278105492102703139593960087420461247319828135344603135 rfl
  have hInt17 : (511471767616216766676620267840312584165674960834280083085090235544672591319105185343519379575368888712899516864887862683253024597065053812863240280102701935265504889364201361 : Int) * 1099511627776 ≤ (1716285697985 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 307887123119114544259058323852489715360246820665383300552440343327360284839529531229210321649119114277298731862667142593744541888140424705044225524276076352680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G027082F02AtanPositive.hi) = N3.frac (1716285697985) 1099511627776 := root129_rup_cert (1716285697985 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G027082F02AtanValue.lo = N3.frac (1716285697983) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G027082F02AtanValue.hi = N3.frac (1716285697985) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1716285697983 : Int) * 1099511627776 = (1716285697983 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G027082F02AtanPositive.lo) = q11EdgeS000G027082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1716285697985 : Int) * 1099511627776 = (1716285697985 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G027082F02AtanPositive.hi) = q11EdgeS000G027082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G027082F02 : EV := ⟨⟨((3266902313145 : Rat) / 1099511627776), ((3266902313251 : Rat) / 1099511627776)⟩, ⟨((1748616139975 : Rat) / 1099511627776), ((3497232279993 : Rat) / 2199023255552)⟩, ⟨((1716285697983 : Rat) / 1099511627776), ((1716285697985 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G027082F02AtU_exact : edge q11EdgeS000G027082F02U q11EdgeS000G027082Y = q11EdgeS000G027082F02 := by
  refine q11Edge082_exact q11EdgeS000G027082F02U q11EdgeS000G027082Y q11EdgeS000G027082F02LogArgument q11EdgeS000G027082F02AtanArgument q11EdgeS000G027082F02LogValue q11EdgeS000G027082F02AtanValue q11EdgeS000G027082F02
    q11EdgeS000G027082F02LogArgument_exact q11EdgeS000G027082F02AtanArgument_exact q11EdgeS000G027082F02LogValue_exact q11EdgeS000G027082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F02U = N3.frac (1533576779623597158469) (312639066994466405000) := rfl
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
  have hInt18 : (0 : Int) * 312639066994466405000 ≤ (1533576779623597158469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1533576779623597158469 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G027082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62527813398893281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62527813398893280 rfl
  have hInt22 : (0 : Int) * 62527813398893281 ≤ (3019273972500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3019273972500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G027082F02LogValue.lo = N3.frac (1748616139975) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G027082F02LogValue.hi = N3.frac (3497232279993) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1748616139975 : Int) * (1099511627776 : Int) = (1748616139975 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F02LogValue.lo) = N3.frac (1748616139975) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3497232279993 : Int) * (2199023255552 : Int) = (3497232279993 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F02LogValue.hi) = N3.frac (3497232279993) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G027082F02AtanValue.lo = N3.frac (1716285697983) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G027082F02AtanValue.hi = N3.frac (1716285697985) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1748616139975 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (649104512199 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F02LogValue.lo) - (1 : Rat)) = N3.frac (649104512199) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343750289457455672946096865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1533576779623597158469 : Int) * (649104512199 : Int) * (343750289457455672946096865280000 : Int) = (995451607457288356377702746663331 : Int) * 312639066994466405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F02LogValue.lo) - (1 : Rat))) = N3.frac (995451607457288356377702746663331) (343750289457455672946096865280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148439309109097955913105408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3019273972500000 : Int) * (1716285697983 : Int) * (2148439309109097955913105408 : Int) = (161935523040439613983359375 : Int) * 62527813398893281 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G027082Y * q11EdgeS000G027082F02AtanValue.lo) = N3.frac (161935523040439613983359375) (2148439309109097955913105408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343750289457455672946096865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148439309109097955913105408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343750289457455672946096865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((995451607457288356377702746663331 : Int) * 2148439309109097955913105408 + (161935523040439613983359375 : Int) * 343750289457455672946096865280000) * (343750289457455672946096865280000 : Int) = (1021361291143758694615040246663331 : Int) * 343750289457455672946096865280000 * 2148439309109097955913105408 := rfl
  have hBridge57 : ((q11EdgeS000G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082F02AtanValue.lo)) = N3.frac (1021361291143758694615040246663331) (343750289457455672946096865280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3497232279993 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298209024441 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F02LogValue.hi) - (1 : Rat)) = N3.frac (1298209024441) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1533576779623597158469 : Int) * (1298209024441 : Int) * (687500578914911345892193730560000 : Int) = (1990903214980520514279220171140829 : Int) * 312639066994466405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F02LogValue.hi) - (1 : Rat))) = N3.frac (1990903214980520514279220171140829) (687500578914911345892193730560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148439309109097955913105408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (3019273972500000 : Int) * (1716285697985 : Int) * (2148439309109097955913105408 : Int) = (161935523040628318606640625 : Int) * 62527813398893281 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G027082Y * q11EdgeS000G027082F02AtanValue.hi) = N3.frac (161935523040628318606640625) (2148439309109097955913105408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148439309109097955913105408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1990903214980520514279220171140829 : Int) * 2148439309109097955913105408 + (161935523040628318606640625 : Int) * 687500578914911345892193730560000) * (687500578914911345892193730560000 : Int) = (2042722582353521576233345171140829 : Int) * 687500578914911345892193730560000 * 2148439309109097955913105408 := rfl
  have hBridge77 : ((q11EdgeS000G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082F02AtanValue.hi)) = N3.frac (2042722582353521576233345171140829) (687500578914911345892193730560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343750289457455672946096865280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3266902313145 : Int) * 343750289457455672946096865280000 ≤ (1021361291143758694615040246663331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45930125229341218086182354681856 rfl
  have hInt80 : (1021361291143758694615040246663331 : Int) * 1099511627776 < ((3266902313145 : Int)+1) * 343750289457455672946096865280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 297820164228114454859914510598143 rfl
  have hBridge81 : (rdn ((q11EdgeS000G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082F02AtanValue.lo))) = N3.frac (3266902313145) 1099511627776 := root129_rdn_cert (3266902313145 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687500578914911345892193730560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3266902313251 : Int)-1) * 687500578914911345892193730560000 < (2042722582353521576233345171140829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 476670556384040447110974804066303 rfl
  have hInt84 : (2042722582353521576233345171140829 : Int) * 1099511627776 ≤ (3266902313251 : Int) * 687500578914911345892193730560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 210830022530870898781218926493696 rfl
  have hBridge85 : (rup ((q11EdgeS000G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082F02AtanValue.hi))) = N3.frac (3266902313251) 1099511627776 := root129_rup_cert (3266902313251 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G027082F02.g.lo = N3.frac (3266902313145) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3266902313145 : Int) * 1099511627776 = (3266902313145 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082F02AtanValue.lo))) = q11EdgeS000G027082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G027082F02.g.hi = N3.frac (3266902313251) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3266902313251 : Int) * 1099511627776 = (3266902313251 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082F02AtanValue.hi))) = q11EdgeS000G027082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G027082F02.l.lo = N3.frac (1748616139975) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1748616139975 : Int) * 1099511627776 = (1748616139975 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F02LogValue.lo) = q11EdgeS000G027082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G027082F02.l.hi = N3.frac (3497232279993) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3497232279993 : Int) * 2199023255552 = (3497232279993 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F02LogValue.hi) = q11EdgeS000G027082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G027082F02.a.lo = N3.frac (1716285697983) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1716285697983 : Int) * 1099511627776 = (1716285697983 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G027082F02AtanValue.lo = q11EdgeS000G027082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G027082F02.a.hi = N3.frac (1716285697985) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1716285697985 : Int) * 1099511627776 = (1716285697985 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G027082F02AtanValue.hi = q11EdgeS000G027082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G027082F02_exact : edge (q11EdgeS000G027082X + frequencyEdge 2) q11EdgeS000G027082Y = q11EdgeS000G027082F02 := by
  rw [q11EdgeS000G027082F02U_exact]
  exact q11EdgeS000G027082F02AtU_exact

end Li2Lean.P0.Q11Data
end
