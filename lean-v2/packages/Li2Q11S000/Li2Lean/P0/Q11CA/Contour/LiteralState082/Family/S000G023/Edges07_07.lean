/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G023.Coordinates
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
def q11EdgeS000G023082P07U : Rat := ((200154004743857237107 : Rat) / 156300772628719230625)
def q11EdgeS000G023082P07LogArgument : Rat := ((40103228230983168707348332677459617729449 : Rat) / 24429931524334586631154955957691937890625)
def q11EdgeS000G023082P07AtanArgument : Rat := ((200154004743857237107 : Rat) / 6450008990625000000)
theorem q11EdgeS000G023082P07U_exact : q11EdgeS000G023082X - pinnedEdge 7 = q11EdgeS000G023082P07U := by
  have hBridge1 : q11EdgeS000G023082X = N3.frac (3007938991609330972481) (1250406181029753845000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156300772628719230625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007938991609330972481 : Int) * 32 - (36 : Int) * 1250406181029753845000) * (156300772628719230625 : Int) = (200154004743857237107 : Int) * 1250406181029753845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G023082X - pinnedEdge 7) = N3.frac (200154004743857237107) (156300772628719230625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G023082P07U = N3.frac (200154004743857237107) (156300772628719230625) := rfl
  have hInt9 : (156300772628719230625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156300772628719230625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (200154004743857237107 : Int) * 156300772628719230625 = (200154004743857237107 : Int) * 156300772628719230625 := rfl
  have hBridge12 : (q11EdgeS000G023082X - pinnedEdge 7) = q11EdgeS000G023082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G023082P07LogArgument_exact : q11EdgeS000G023082P07U ^ 2 + q11EdgeS000G023082Y ^ 2 = q11EdgeS000G023082P07LogArgument := by
  have hBridge1 : q11EdgeS000G023082P07U = N3.frac (200154004743857237107) (156300772628719230625) := rfl
  have hInt2 : (156300772628719230625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156300772628719230625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24429931524334586631154955957691937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200154004743857237107 : Int) * (200154004743857237107 : Int) * (24429931524334586631154955957691937890625 : Int) = (40061625615004025376010442052459617729449 : Int) * 156300772628719230625 * 156300772628719230625 := rfl
  have hBridge6 : (q11EdgeS000G023082P07U * q11EdgeS000G023082P07U) = N3.frac (40061625615004025376010442052459617729449) (24429931524334586631154955957691937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P07U ^ 2) = (q11EdgeS000G023082P07U * q11EdgeS000G023082P07U) := pow_two q11EdgeS000G023082P07U
  have hBridge8 : (q11EdgeS000G023082P07U ^ 2) = N3.frac (40061625615004025376010442052459617729449) (24429931524334586631154955957691937890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
  have hInt10 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62540624702296541775756687251691361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10320014385000000 : Int) * (10320014385000000 : Int) * (62540624702296541775756687251691361 : Int) = (106502696906606928225000000000000 : Int) * 250081236205950769 * 250081236205950769 := rfl
  have hBridge14 : (q11EdgeS000G023082Y * q11EdgeS000G023082Y) = N3.frac (106502696906606928225000000000000) (62540624702296541775756687251691361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G023082Y ^ 2) = (q11EdgeS000G023082Y * q11EdgeS000G023082Y) := pow_two q11EdgeS000G023082Y
  have hBridge16 : (q11EdgeS000G023082Y ^ 2) = N3.frac (106502696906606928225000000000000) (62540624702296541775756687251691361) := hBridge15.trans hBridge14
  have hInt17 : (24429931524334586631154955957691937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62540624702296541775756687251691361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24429931524334586631154955957691937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((40061625615004025376010442052459617729449 : Int) * 62540624702296541775756687251691361 + (106502696906606928225000000000000 : Int) * 24429931524334586631154955957691937890625) * (24429931524334586631154955957691937890625 : Int) = (40103228230983168707348332677459617729449 : Int) * 24429931524334586631154955957691937890625 * 62540624702296541775756687251691361 := rfl
  have hBridge21 : ((q11EdgeS000G023082P07U ^ 2) + (q11EdgeS000G023082Y ^ 2)) = N3.frac (40103228230983168707348332677459617729449) (24429931524334586631154955957691937890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G023082P07LogArgument = N3.frac (40103228230983168707348332677459617729449) (24429931524334586631154955957691937890625) := rfl
  have hInt23 : (24429931524334586631154955957691937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24429931524334586631154955957691937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40103228230983168707348332677459617729449 : Int) * 24429931524334586631154955957691937890625 = (40103228230983168707348332677459617729449 : Int) * 24429931524334586631154955957691937890625 := rfl
  have hBridge26 : ((q11EdgeS000G023082P07U ^ 2) + (q11EdgeS000G023082Y ^ 2)) = q11EdgeS000G023082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G023082P07AtanArgument_exact : q11EdgeS000G023082P07U / q11EdgeS000G023082Y = q11EdgeS000G023082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G023082P07U = N3.frac (200154004743857237107) (156300772628719230625) := rfl
  have hBridge2 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
  have hInt3 : (156300772628719230625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6450008990625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10320014385000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (200154004743857237107 : Int) * 250081236205950769 * (6450008990625000000 : Int) = (200154004743857237107 : Int) * 156300772628719230625 * (10320014385000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G023082P07U / q11EdgeS000G023082Y) = N3.frac (200154004743857237107) (6450008990625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G023082P07AtanArgument = N3.frac (200154004743857237107) (6450008990625000000) := rfl
  have hInt10 : (6450008990625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6450008990625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200154004743857237107 : Int) * 6450008990625000000 = (200154004743857237107 : Int) * 6450008990625000000 := rfl
  have hBridge13 : (q11EdgeS000G023082P07U / q11EdgeS000G023082Y) = q11EdgeS000G023082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G023082P07LogK : Int := 1
def q11EdgeS000G023082P07LogDown : Rat := ((902457825299 : Rat) / 1099511627776)
def q11EdgeS000G023082P07LogUp : Rat := ((225614456325 : Rat) / 274877906944)
def q11EdgeS000G023082P07LogY : Rat := ((-197053802477 : Rat) / 2001969453075)
theorem q11EdgeS000G023082P07LogK_exact : logRed q11EdgeS000G023082P07LogArgument = q11EdgeS000G023082P07LogK := by
  have hBridge1 : q11EdgeS000G023082P07LogArgument = N3.frac (40103228230983168707348332677459617729449) (24429931524334586631154955957691937890625) := rfl
  have hInt2 : (24429931524334586631154955957691937890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8687264729770434929926267874234780249299 : Int) * 40103228230983168707348332677459617729449 + (-14260676900134836517683925845864998218698 : Int) * 24429931524334586631154955957691937890625 = 1 := rfl
  have hBridge4 : q11EdgeS000G023082P07LogArgument.num = (40103228230983168707348332677459617729449 : Int) ∧ q11EdgeS000G023082P07LogArgument.den = (24429931524334586631154955957691937890625 : Nat) := N3.canonical hInt2 (8687264729770434929926267874234780249299) (-14260676900134836517683925845864998218698) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 40103228230983168707348332677459617729449 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (40103228230983168707348332677459617729449 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 40103228230983168707348332677459617729449 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24429931524334586631154955957691937890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24429931524334586631154955957691937890625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24429931524334586631154955957691937890625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (24429931524334586631154955957691937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24429931524334586631154955957691937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40103228230983168707348332677459617729449 : Int) * 1 * (24429931524334586631154955957691937890625 : Int) = (40103228230983168707348332677459617729449 : Int) * 24429931524334586631154955957691937890625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G023082P07LogArgument / pow2z (0 : Int)) = N3.frac (40103228230983168707348332677459617729449) (24429931524334586631154955957691937890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24429931524334586631154955957691937890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24429931524334586631154955957691937890624 rfl
  have hInt41 : (4 : Int) * 24429931524334586631154955957691937890625 < (40103228230983168707348332677459617729449 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22589958595611159597425174201611101625846 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G023082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G023082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G023082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 40103228230983168707348332677459617729449 : Int) - (Nat.log2 24429931524334586631154955957691937890625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G023082P07LogArgument (0) he hBridge42
theorem q11EdgeS000G023082P07LogDown_exact : rdn (q11EdgeS000G023082P07LogArgument / pow2z q11EdgeS000G023082P07LogK) = q11EdgeS000G023082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G023082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G023082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G023082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P07LogArgument = N3.frac (40103228230983168707348332677459617729449) (24429931524334586631154955957691937890625) := rfl
  have hInt10 : (24429931524334586631154955957691937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48859863048669173262309911915383875781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40103228230983168707348332677459617729449 : Int) * 1 * (48859863048669173262309911915383875781250 : Int) = (40103228230983168707348332677459617729449 : Int) * 24429931524334586631154955957691937890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P07LogArgument / pow2z q11EdgeS000G023082P07LogK) = N3.frac (40103228230983168707348332677459617729449) (48859863048669173262309911915383875781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48859863048669173262309911915383875781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902457825299 : Int) * 48859863048669173262309911915383875781250 ≤ (40103228230983168707348332677459617729449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11790443870550646303616433896349521731674 rfl
  have hInt18 : (40103228230983168707348332677459617729449 : Int) * 1099511627776 < ((902457825299 : Int)+1) * 48859863048669173262309911915383875781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37069419178118526958693478019034354049575 rfl
  have hBridge19 : (rdn (q11EdgeS000G023082P07LogArgument / pow2z q11EdgeS000G023082P07LogK)) = N3.frac (902457825299) 1099511627776 := root129_rdn_cert (902457825299 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G023082P07LogDown = N3.frac (902457825299) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902457825299 : Int) * 1099511627776 = (902457825299 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G023082P07LogArgument / pow2z q11EdgeS000G023082P07LogK)) = q11EdgeS000G023082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G023082P07LogUp_exact : rup (q11EdgeS000G023082P07LogArgument / pow2z q11EdgeS000G023082P07LogK) = q11EdgeS000G023082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G023082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G023082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G023082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P07LogArgument = N3.frac (40103228230983168707348332677459617729449) (24429931524334586631154955957691937890625) := rfl
  have hInt10 : (24429931524334586631154955957691937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48859863048669173262309911915383875781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40103228230983168707348332677459617729449 : Int) * 1 * (48859863048669173262309911915383875781250 : Int) = (40103228230983168707348332677459617729449 : Int) * 24429931524334586631154955957691937890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P07LogArgument / pow2z q11EdgeS000G023082P07LogK) = N3.frac (40103228230983168707348332677459617729449) (48859863048669173262309911915383875781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48859863048669173262309911915383875781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902457825300 : Int)-1) * 48859863048669173262309911915383875781250 < (40103228230983168707348332677459617729449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11790443870550646303616433896349521731673 rfl
  have hInt18 : (40103228230983168707348332677459617729449 : Int) * 1099511627776 ≤ (902457825300 : Int) * 48859863048669173262309911915383875781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37069419178118526958693478019034354049576 rfl
  have hBridge19 : (rup (q11EdgeS000G023082P07LogArgument / pow2z q11EdgeS000G023082P07LogK)) = N3.frac (902457825300) 1099511627776 := root129_rup_cert (902457825300 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G023082P07LogUp = N3.frac (225614456325) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902457825300 : Int) * 274877906944 = (225614456325 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G023082P07LogArgument / pow2z q11EdgeS000G023082P07LogK)) = q11EdgeS000G023082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G023082P07LogY_exact : logCoordinate q11EdgeS000G023082P07LogDown = q11EdgeS000G023082P07LogY := by
  have hBridge1 : q11EdgeS000G023082P07LogDown = N3.frac (902457825299) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((902457825299 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-197053802477 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G023082P07LogDown - (1 : Rat)) = N3.frac (-197053802477) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((902457825299 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2001969453075 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G023082P07LogDown + (1 : Rat)) = N3.frac (2001969453075) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-197053802477 : Int) * 1099511627776 * (2001969453075 : Int) = (-197053802477 : Int) * 1099511627776 * (2001969453075 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G023082P07LogDown - (1 : Rat)) / (q11EdgeS000G023082P07LogDown + (1 : Rat))) = N3.frac (-197053802477) (2001969453075) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G023082P07LogDown = ((q11EdgeS000G023082P07LogDown - (1 : Rat)) / (q11EdgeS000G023082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G023082P07LogDown = N3.frac (-197053802477) (2001969453075) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G023082P07LogY = N3.frac (-197053802477) (2001969453075) := rfl
  have hInt23 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-197053802477 : Int) * 2001969453075 = (-197053802477 : Int) * 2001969453075 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G023082P07LogDown = q11EdgeS000G023082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G023082P07LogH0 : Rat := ((3804121396535261840498016639772244362417453512307358813666485484589466395171810014763366661387337695488868773181980277498508 : Rat) / 3791804134905470764559507367828497265041004002422977793296221904131660054477776806315570082721413959261129161167144775390625)
def q11EdgeS000G023082P07LogH1 : Rat := ((317208288656091299930548952926704557877622868627688633933802707118163610535142223024405133077253427 : Rat) / 946086842677339046116990517058744502375503238863887783123396466773559541516475972366317291259765625)
def q11EdgeS000G023082P07LogH2 : Rat := ((47540515185241348871062308126192023688231732143843442203550156588769045088 : Rat) / 236056579412293491430448598948507112131172524857332025207021832078369140625)
def q11EdgeS000G023082P07LogH3 : Rat := ((59345433604274254231401224991690554823790647999629 : Rat) / 412286635001704344542177221891475226908630124609375)
def q11EdgeS000G023082P07LogH4 : Rat := ((1645784089301309691797468 : Rat) / 14695566200499853632170625)
def q11EdgeS000G023082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G023082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G023082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G023082P07LogP1 : Rat := ((38830201070644531335529 : Rat) / 4007881691045414626955625)
def q11EdgeS000G023082P07LogP2 : Rat := ((1507784515186683707609428830274538796377709841 : Rat) / 16063115649417052384760151502265268580855719140625)
def q11EdgeS000G023082P07LogP3 : Rat := ((58547575895903211320230429540237255268751985550301579381346176240889 : Rat) / 64379067112443679481031436076865576035774324961090552329187772385009765625)
def q11EdgeS000G023082P07LogP4 : Rat := ((2273414144236742832107419723251828307638150938461834935584044617676753686113647595988245281 : Rat) / 258023684366547012577361050106930318829682701508333031760926309120061693140857083372631988525390625)
def q11EdgeS000G023082P07LogP5 : Rat := ((88277128337559992507207786188683360486524874217395272365917841552267555859711325277873692564424614623548161888649 : Rat) / 1034128400428764753970774736680499254102092000660812125444424155672270923948484583540610022560385625253035225772857666015625)
def q11EdgeS000G023082P07LogP6 : Rat := ((3427818643286546717666644235479973713845953458538396942023420916156645842467619490932605454585726182791560836701908261009174038955510321 : Rat) / 4144664282268527362715277159830422144864846137104656392488417015221840626677834585914279636717399629483654051948998827648748036904394626617431640625)
theorem q11EdgeS000G023082P07LogH6_exact : hsum (q11EdgeS000G023082P07LogY ^ 2) 6 0 = q11EdgeS000G023082P07LogH6 := by
  have hBridge1 : q11EdgeS000G023082P07LogY = N3.frac (-197053802477) (2001969453075) := rfl
  have hInt2 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197053802477 : Int) * (-197053802477 : Int) * (4007881691045414626955625 : Int) = (38830201070644531335529 : Int) * 2001969453075 * 2001969453075 := rfl
  have hBridge6 : (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogY) = N3.frac (38830201070644531335529) (4007881691045414626955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P07LogY ^ 2) = (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogY) := pow_two q11EdgeS000G023082P07LogY
  have hBridge8 : (q11EdgeS000G023082P07LogY ^ 2) = N3.frac (38830201070644531335529) (4007881691045414626955625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G023082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G023082P07LogH5_exact : hsum (q11EdgeS000G023082P07LogY ^ 2) 5 1 = q11EdgeS000G023082P07LogH5 := by
  have hBridge1 : q11EdgeS000G023082P07LogY = N3.frac (-197053802477) (2001969453075) := rfl
  have hInt2 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197053802477 : Int) * (-197053802477 : Int) * (4007881691045414626955625 : Int) = (38830201070644531335529 : Int) * 2001969453075 * 2001969453075 := rfl
  have hBridge6 : (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogY) = N3.frac (38830201070644531335529) (4007881691045414626955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P07LogY ^ 2) = (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogY) := pow_two q11EdgeS000G023082P07LogY
  have hBridge8 : (q11EdgeS000G023082P07LogY ^ 2) = N3.frac (38830201070644531335529) (4007881691045414626955625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38830201070644531335529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4007881691045414626955625 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G023082P07LogY ^ 2) * q11EdgeS000G023082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G023082P07LogY ^ 2) * q11EdgeS000G023082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G023082P07LogY ^ 2) * q11EdgeS000G023082P07LogH6)) = q11EdgeS000G023082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P07LogY ^ 2) 5 0 q11EdgeS000G023082P07LogH6 q11EdgeS000G023082P07LogH5 q11EdgeS000G023082P07LogH6_exact hBridge32
theorem q11EdgeS000G023082P07LogH4_exact : hsum (q11EdgeS000G023082P07LogY ^ 2) 4 2 = q11EdgeS000G023082P07LogH4 := by
  have hBridge1 : q11EdgeS000G023082P07LogY = N3.frac (-197053802477) (2001969453075) := rfl
  have hInt2 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197053802477 : Int) * (-197053802477 : Int) * (4007881691045414626955625 : Int) = (38830201070644531335529 : Int) * 2001969453075 * 2001969453075 := rfl
  have hBridge6 : (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogY) = N3.frac (38830201070644531335529) (4007881691045414626955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P07LogY ^ 2) = (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogY) := pow_two q11EdgeS000G023082P07LogY
  have hBridge8 : (q11EdgeS000G023082P07LogY ^ 2) = N3.frac (38830201070644531335529) (4007881691045414626955625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P07LogH4 = N3.frac (1645784089301309691797468) (14695566200499853632170625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44086698601499560896511875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38830201070644531335529 : Int) * (1 : Int) * (44086698601499560896511875 : Int) = (38830201070644531335529 : Int) * 4007881691045414626955625 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G023082P07LogY ^ 2) * q11EdgeS000G023082P07LogH5) = N3.frac (38830201070644531335529) (44086698601499560896511875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44086698601499560896511875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14695566200499853632170625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44086698601499560896511875 + (38830201070644531335529 : Int) * 9) * (14695566200499853632170625 : Int) = (1645784089301309691797468 : Int) * 9 * 44086698601499560896511875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G023082P07LogY ^ 2) * q11EdgeS000G023082P07LogH5)) = N3.frac (1645784089301309691797468) (14695566200499853632170625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14695566200499853632170625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14695566200499853632170625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1645784089301309691797468 : Int) * 14695566200499853632170625 = (1645784089301309691797468 : Int) * 14695566200499853632170625 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G023082P07LogY ^ 2) * q11EdgeS000G023082P07LogH5)) = q11EdgeS000G023082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P07LogY ^ 2) 4 1 q11EdgeS000G023082P07LogH5 q11EdgeS000G023082P07LogH4 q11EdgeS000G023082P07LogH5_exact hBridge32
theorem q11EdgeS000G023082P07LogH3_exact : hsum (q11EdgeS000G023082P07LogY ^ 2) 3 3 = q11EdgeS000G023082P07LogH3 := by
  have hBridge1 : q11EdgeS000G023082P07LogY = N3.frac (-197053802477) (2001969453075) := rfl
  have hInt2 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197053802477 : Int) * (-197053802477 : Int) * (4007881691045414626955625 : Int) = (38830201070644531335529 : Int) * 2001969453075 * 2001969453075 := rfl
  have hBridge6 : (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogY) = N3.frac (38830201070644531335529) (4007881691045414626955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P07LogY ^ 2) = (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogY) := pow_two q11EdgeS000G023082P07LogY
  have hBridge8 : (q11EdgeS000G023082P07LogY ^ 2) = N3.frac (38830201070644531335529) (4007881691045414626955625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P07LogH3 = N3.frac (59345433604274254231401224991690554823790647999629) (412286635001704344542177221891475226908630124609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P07LogH4 = N3.frac (1645784089301309691797468) (14695566200499853632170625) := rfl
  have hInt19 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14695566200499853632170625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58898090714529192077453888841639318129804303515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38830201070644531335529 : Int) * (1645784089301309691797468 : Int) * (58898090714529192077453888841639318129804303515625 : Int) = (63906127106437450563905164293033813426620640572 : Int) * 4007881691045414626955625 * 14695566200499853632170625 := rfl
  have hBridge23 : ((q11EdgeS000G023082P07LogY ^ 2) * q11EdgeS000G023082P07LogH4) = N3.frac (63906127106437450563905164293033813426620640572) (58898090714529192077453888841639318129804303515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58898090714529192077453888841639318129804303515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (412286635001704344542177221891475226908630124609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58898090714529192077453888841639318129804303515625 + (63906127106437450563905164293033813426620640572 : Int) * 7) * (412286635001704344542177221891475226908630124609375 : Int) = (59345433604274254231401224991690554823790647999629 : Int) * 7 * 58898090714529192077453888841639318129804303515625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G023082P07LogY ^ 2) * q11EdgeS000G023082P07LogH4)) = N3.frac (59345433604274254231401224991690554823790647999629) (412286635001704344542177221891475226908630124609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (412286635001704344542177221891475226908630124609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (412286635001704344542177221891475226908630124609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59345433604274254231401224991690554823790647999629 : Int) * 412286635001704344542177221891475226908630124609375 = (59345433604274254231401224991690554823790647999629 : Int) * 412286635001704344542177221891475226908630124609375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G023082P07LogY ^ 2) * q11EdgeS000G023082P07LogH4)) = q11EdgeS000G023082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P07LogY ^ 2) 3 2 q11EdgeS000G023082P07LogH4 q11EdgeS000G023082P07LogH3 q11EdgeS000G023082P07LogH4_exact hBridge32
theorem q11EdgeS000G023082P07LogH2_exact : hsum (q11EdgeS000G023082P07LogY ^ 2) 2 4 = q11EdgeS000G023082P07LogH2 := by
  have hBridge1 : q11EdgeS000G023082P07LogY = N3.frac (-197053802477) (2001969453075) := rfl
  have hInt2 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197053802477 : Int) * (-197053802477 : Int) * (4007881691045414626955625 : Int) = (38830201070644531335529 : Int) * 2001969453075 * 2001969453075 := rfl
  have hBridge6 : (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogY) = N3.frac (38830201070644531335529) (4007881691045414626955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P07LogY ^ 2) = (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogY) := pow_two q11EdgeS000G023082P07LogY
  have hBridge8 : (q11EdgeS000G023082P07LogY ^ 2) = N3.frac (38830201070644531335529) (4007881691045414626955625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P07LogH2 = N3.frac (47540515185241348871062308126192023688231732143843442203550156588769045088) (236056579412293491430448598948507112131172524857332025207021832078369140625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P07LogH3 = N3.frac (59345433604274254231401224991690554823790647999629) (412286635001704344542177221891475226908630124609375) := rfl
  have hInt19 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (412286635001704344542177221891475226908630124609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (236056579412293491430448598948507112131172524857332025207021832078369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38830201070644531335529 : Int) * (59345433604274254231401224991690554823790647999629 : Int) * (236056579412293491430448598948507112131172524857332025207021832078369140625 : Int) = (329199302782650584972588336490601261997227172377037162145790173095216963 : Int) * 4007881691045414626955625 * 412286635001704344542177221891475226908630124609375 := rfl
  have hBridge23 : ((q11EdgeS000G023082P07LogY ^ 2) * q11EdgeS000G023082P07LogH3) = N3.frac (329199302782650584972588336490601261997227172377037162145790173095216963) (236056579412293491430448598948507112131172524857332025207021832078369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (236056579412293491430448598948507112131172524857332025207021832078369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (236056579412293491430448598948507112131172524857332025207021832078369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 236056579412293491430448598948507112131172524857332025207021832078369140625 + (329199302782650584972588336490601261997227172377037162145790173095216963 : Int) * 5) * (236056579412293491430448598948507112131172524857332025207021832078369140625 : Int) = (47540515185241348871062308126192023688231732143843442203550156588769045088 : Int) * 5 * 236056579412293491430448598948507112131172524857332025207021832078369140625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G023082P07LogY ^ 2) * q11EdgeS000G023082P07LogH3)) = N3.frac (47540515185241348871062308126192023688231732143843442203550156588769045088) (236056579412293491430448598948507112131172524857332025207021832078369140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (236056579412293491430448598948507112131172524857332025207021832078369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (236056579412293491430448598948507112131172524857332025207021832078369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47540515185241348871062308126192023688231732143843442203550156588769045088 : Int) * 236056579412293491430448598948507112131172524857332025207021832078369140625 = (47540515185241348871062308126192023688231732143843442203550156588769045088 : Int) * 236056579412293491430448598948507112131172524857332025207021832078369140625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G023082P07LogY ^ 2) * q11EdgeS000G023082P07LogH3)) = q11EdgeS000G023082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P07LogY ^ 2) 2 3 q11EdgeS000G023082P07LogH3 q11EdgeS000G023082P07LogH2 q11EdgeS000G023082P07LogH3_exact hBridge32
theorem q11EdgeS000G023082P07LogH1_exact : hsum (q11EdgeS000G023082P07LogY ^ 2) 1 5 = q11EdgeS000G023082P07LogH1 := by
  have hBridge1 : q11EdgeS000G023082P07LogY = N3.frac (-197053802477) (2001969453075) := rfl
  have hInt2 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197053802477 : Int) * (-197053802477 : Int) * (4007881691045414626955625 : Int) = (38830201070644531335529 : Int) * 2001969453075 * 2001969453075 := rfl
  have hBridge6 : (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogY) = N3.frac (38830201070644531335529) (4007881691045414626955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P07LogY ^ 2) = (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogY) := pow_two q11EdgeS000G023082P07LogY
  have hBridge8 : (q11EdgeS000G023082P07LogY ^ 2) = N3.frac (38830201070644531335529) (4007881691045414626955625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P07LogH1 = N3.frac (317208288656091299930548952926704557877622868627688633933802707118163610535142223024405133077253427) (946086842677339046116990517058744502375503238863887783123396466773559541516475972366317291259765625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P07LogH2 = N3.frac (47540515185241348871062308126192023688231732143843442203550156588769045088) (236056579412293491430448598948507112131172524857332025207021832078369140625) := rfl
  have hInt19 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (236056579412293491430448598948507112131172524857332025207021832078369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (946086842677339046116990517058744502375503238863887783123396466773559541516475972366317291259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38830201070644531335529 : Int) * (47540515185241348871062308126192023688231732143843442203550156588769045088 : Int) * (946086842677339046116990517058744502375503238863887783123396466773559541516475972366317291259765625 : Int) = (1846007763644951224885447240456390419121789006392706226003884860310430029650232235632702657331552 : Int) * 4007881691045414626955625 * 236056579412293491430448598948507112131172524857332025207021832078369140625 := rfl
  have hBridge23 : ((q11EdgeS000G023082P07LogY ^ 2) * q11EdgeS000G023082P07LogH2) = N3.frac (1846007763644951224885447240456390419121789006392706226003884860310430029650232235632702657331552) (946086842677339046116990517058744502375503238863887783123396466773559541516475972366317291259765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (946086842677339046116990517058744502375503238863887783123396466773559541516475972366317291259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (946086842677339046116990517058744502375503238863887783123396466773559541516475972366317291259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 946086842677339046116990517058744502375503238863887783123396466773559541516475972366317291259765625 + (1846007763644951224885447240456390419121789006392706226003884860310430029650232235632702657331552 : Int) * 3) * (946086842677339046116990517058744502375503238863887783123396466773559541516475972366317291259765625 : Int) = (317208288656091299930548952926704557877622868627688633933802707118163610535142223024405133077253427 : Int) * 3 * 946086842677339046116990517058744502375503238863887783123396466773559541516475972366317291259765625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G023082P07LogY ^ 2) * q11EdgeS000G023082P07LogH2)) = N3.frac (317208288656091299930548952926704557877622868627688633933802707118163610535142223024405133077253427) (946086842677339046116990517058744502375503238863887783123396466773559541516475972366317291259765625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (946086842677339046116990517058744502375503238863887783123396466773559541516475972366317291259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (946086842677339046116990517058744502375503238863887783123396466773559541516475972366317291259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (317208288656091299930548952926704557877622868627688633933802707118163610535142223024405133077253427 : Int) * 946086842677339046116990517058744502375503238863887783123396466773559541516475972366317291259765625 = (317208288656091299930548952926704557877622868627688633933802707118163610535142223024405133077253427 : Int) * 946086842677339046116990517058744502375503238863887783123396466773559541516475972366317291259765625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G023082P07LogY ^ 2) * q11EdgeS000G023082P07LogH2)) = q11EdgeS000G023082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P07LogY ^ 2) 1 4 q11EdgeS000G023082P07LogH2 q11EdgeS000G023082P07LogH1 q11EdgeS000G023082P07LogH2_exact hBridge32
theorem q11EdgeS000G023082P07LogH0_exact : hsum (q11EdgeS000G023082P07LogY ^ 2) 0 6 = q11EdgeS000G023082P07LogH0 := by
  have hBridge1 : q11EdgeS000G023082P07LogY = N3.frac (-197053802477) (2001969453075) := rfl
  have hInt2 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197053802477 : Int) * (-197053802477 : Int) * (4007881691045414626955625 : Int) = (38830201070644531335529 : Int) * 2001969453075 * 2001969453075 := rfl
  have hBridge6 : (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogY) = N3.frac (38830201070644531335529) (4007881691045414626955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P07LogY ^ 2) = (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogY) := pow_two q11EdgeS000G023082P07LogY
  have hBridge8 : (q11EdgeS000G023082P07LogY ^ 2) = N3.frac (38830201070644531335529) (4007881691045414626955625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P07LogH0 = N3.frac (3804121396535261840498016639772244362417453512307358813666485484589466395171810014763366661387337695488868773181980277498508) (3791804134905470764559507367828497265041004002422977793296221904131660054477776806315570082721413959261129161167144775390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P07LogH1 = N3.frac (317208288656091299930548952926704557877622868627688633933802707118163610535142223024405133077253427) (946086842677339046116990517058744502375503238863887783123396466773559541516475972366317291259765625) := rfl
  have hInt19 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (946086842677339046116990517058744502375503238863887783123396466773559541516475972366317291259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3791804134905470764559507367828497265041004002422977793296221904131660054477776806315570082721413959261129161167144775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38830201070644531335529 : Int) * (317208288656091299930548952926704557877622868627688633933802707118163610535142223024405133077253427 : Int) * (3791804134905470764559507367828497265041004002422977793296221904131660054477776806315570082721413959261129161167144775390625 : Int) = (12317261629791075938509271943747097376449509884381020370263580457806340694033208447796578665923736227739612014835502107883 : Int) * 4007881691045414626955625 * 946086842677339046116990517058744502375503238863887783123396466773559541516475972366317291259765625 := rfl
  have hBridge23 : ((q11EdgeS000G023082P07LogY ^ 2) * q11EdgeS000G023082P07LogH1) = N3.frac (12317261629791075938509271943747097376449509884381020370263580457806340694033208447796578665923736227739612014835502107883) (3791804134905470764559507367828497265041004002422977793296221904131660054477776806315570082721413959261129161167144775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3791804134905470764559507367828497265041004002422977793296221904131660054477776806315570082721413959261129161167144775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3791804134905470764559507367828497265041004002422977793296221904131660054477776806315570082721413959261129161167144775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3791804134905470764559507367828497265041004002422977793296221904131660054477776806315570082721413959261129161167144775390625 + (12317261629791075938509271943747097376449509884381020370263580457806340694033208447796578665923736227739612014835502107883 : Int) * 1) * (3791804134905470764559507367828497265041004002422977793296221904131660054477776806315570082721413959261129161167144775390625 : Int) = (3804121396535261840498016639772244362417453512307358813666485484589466395171810014763366661387337695488868773181980277498508 : Int) * 1 * 3791804134905470764559507367828497265041004002422977793296221904131660054477776806315570082721413959261129161167144775390625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G023082P07LogY ^ 2) * q11EdgeS000G023082P07LogH1)) = N3.frac (3804121396535261840498016639772244362417453512307358813666485484589466395171810014763366661387337695488868773181980277498508) (3791804134905470764559507367828497265041004002422977793296221904131660054477776806315570082721413959261129161167144775390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3791804134905470764559507367828497265041004002422977793296221904131660054477776806315570082721413959261129161167144775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3791804134905470764559507367828497265041004002422977793296221904131660054477776806315570082721413959261129161167144775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3804121396535261840498016639772244362417453512307358813666485484589466395171810014763366661387337695488868773181980277498508 : Int) * 3791804134905470764559507367828497265041004002422977793296221904131660054477776806315570082721413959261129161167144775390625 = (3804121396535261840498016639772244362417453512307358813666485484589466395171810014763366661387337695488868773181980277498508 : Int) * 3791804134905470764559507367828497265041004002422977793296221904131660054477776806315570082721413959261129161167144775390625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G023082P07LogY ^ 2) * q11EdgeS000G023082P07LogH1)) = q11EdgeS000G023082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P07LogY ^ 2) 0 5 q11EdgeS000G023082P07LogH1 q11EdgeS000G023082P07LogH0 q11EdgeS000G023082P07LogH1_exact hBridge32
theorem q11EdgeS000G023082P07LogP0_exact : (q11EdgeS000G023082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G023082P07LogP0 := by
  have hBridge1 : q11EdgeS000G023082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G023082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G023082P07LogP1_exact : (q11EdgeS000G023082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G023082P07LogP1 := by
  have hBridge1 : q11EdgeS000G023082P07LogP1 = N3.frac (38830201070644531335529) (4007881691045414626955625) := rfl
  have hBridge2 : q11EdgeS000G023082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G023082P07LogY = N3.frac (-197053802477) (2001969453075) := rfl
  have hInt4 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197053802477 : Int) * (-197053802477 : Int) * (4007881691045414626955625 : Int) = (38830201070644531335529 : Int) * 2001969453075 * 2001969453075 := rfl
  have hBridge8 : (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogY) = N3.frac (38830201070644531335529) (4007881691045414626955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P07LogY ^ 2) = (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogY) := pow_two q11EdgeS000G023082P07LogY
  have hBridge10 : (q11EdgeS000G023082P07LogY ^ 2) = N3.frac (38830201070644531335529) (4007881691045414626955625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (38830201070644531335529 : Int) * (4007881691045414626955625 : Int) = (38830201070644531335529 : Int) * 1 * 4007881691045414626955625 := rfl
  have hBridge15 : (q11EdgeS000G023082P07LogP0 * (q11EdgeS000G023082P07LogY ^ 2)) = N3.frac (38830201070644531335529) (4007881691045414626955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38830201070644531335529 : Int) * 4007881691045414626955625 = (38830201070644531335529 : Int) * 4007881691045414626955625 := rfl
  have hBridge19 : (q11EdgeS000G023082P07LogP0 * (q11EdgeS000G023082P07LogY ^ 2)) = q11EdgeS000G023082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P07LogY ^ 2) 0 q11EdgeS000G023082P07LogP0 q11EdgeS000G023082P07LogP1 q11EdgeS000G023082P07LogP0_exact hBridge19
theorem q11EdgeS000G023082P07LogP2_exact : (q11EdgeS000G023082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G023082P07LogP2 := by
  have hBridge1 : q11EdgeS000G023082P07LogP2 = N3.frac (1507784515186683707609428830274538796377709841) (16063115649417052384760151502265268580855719140625) := rfl
  have hBridge2 : q11EdgeS000G023082P07LogP1 = N3.frac (38830201070644531335529) (4007881691045414626955625) := rfl
  have hBridge3 : q11EdgeS000G023082P07LogY = N3.frac (-197053802477) (2001969453075) := rfl
  have hInt4 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197053802477 : Int) * (-197053802477 : Int) * (4007881691045414626955625 : Int) = (38830201070644531335529 : Int) * 2001969453075 * 2001969453075 := rfl
  have hBridge8 : (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogY) = N3.frac (38830201070644531335529) (4007881691045414626955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P07LogY ^ 2) = (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogY) := pow_two q11EdgeS000G023082P07LogY
  have hBridge10 : (q11EdgeS000G023082P07LogY ^ 2) = N3.frac (38830201070644531335529) (4007881691045414626955625) := hBridge9.trans hBridge8
  have hInt11 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16063115649417052384760151502265268580855719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38830201070644531335529 : Int) * (38830201070644531335529 : Int) * (16063115649417052384760151502265268580855719140625 : Int) = (1507784515186683707609428830274538796377709841 : Int) * 4007881691045414626955625 * 4007881691045414626955625 := rfl
  have hBridge15 : (q11EdgeS000G023082P07LogP1 * (q11EdgeS000G023082P07LogY ^ 2)) = N3.frac (1507784515186683707609428830274538796377709841) (16063115649417052384760151502265268580855719140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16063115649417052384760151502265268580855719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16063115649417052384760151502265268580855719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1507784515186683707609428830274538796377709841 : Int) * 16063115649417052384760151502265268580855719140625 = (1507784515186683707609428830274538796377709841 : Int) * 16063115649417052384760151502265268580855719140625 := rfl
  have hBridge19 : (q11EdgeS000G023082P07LogP1 * (q11EdgeS000G023082P07LogY ^ 2)) = q11EdgeS000G023082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P07LogY ^ 2) 1 q11EdgeS000G023082P07LogP1 q11EdgeS000G023082P07LogP2 q11EdgeS000G023082P07LogP1_exact hBridge19
theorem q11EdgeS000G023082P07LogP3_exact : (q11EdgeS000G023082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G023082P07LogP3 := by
  have hBridge1 : q11EdgeS000G023082P07LogP3 = N3.frac (58547575895903211320230429540237255268751985550301579381346176240889) (64379067112443679481031436076865576035774324961090552329187772385009765625) := rfl
  have hBridge2 : q11EdgeS000G023082P07LogP2 = N3.frac (1507784515186683707609428830274538796377709841) (16063115649417052384760151502265268580855719140625) := rfl
  have hBridge3 : q11EdgeS000G023082P07LogY = N3.frac (-197053802477) (2001969453075) := rfl
  have hInt4 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197053802477 : Int) * (-197053802477 : Int) * (4007881691045414626955625 : Int) = (38830201070644531335529 : Int) * 2001969453075 * 2001969453075 := rfl
  have hBridge8 : (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogY) = N3.frac (38830201070644531335529) (4007881691045414626955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P07LogY ^ 2) = (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogY) := pow_two q11EdgeS000G023082P07LogY
  have hBridge10 : (q11EdgeS000G023082P07LogY ^ 2) = N3.frac (38830201070644531335529) (4007881691045414626955625) := hBridge9.trans hBridge8
  have hInt11 : (16063115649417052384760151502265268580855719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64379067112443679481031436076865576035774324961090552329187772385009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1507784515186683707609428830274538796377709841 : Int) * (38830201070644531335529 : Int) * (64379067112443679481031436076865576035774324961090552329187772385009765625 : Int) = (58547575895903211320230429540237255268751985550301579381346176240889 : Int) * 16063115649417052384760151502265268580855719140625 * 4007881691045414626955625 := rfl
  have hBridge15 : (q11EdgeS000G023082P07LogP2 * (q11EdgeS000G023082P07LogY ^ 2)) = N3.frac (58547575895903211320230429540237255268751985550301579381346176240889) (64379067112443679481031436076865576035774324961090552329187772385009765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64379067112443679481031436076865576035774324961090552329187772385009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64379067112443679481031436076865576035774324961090552329187772385009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58547575895903211320230429540237255268751985550301579381346176240889 : Int) * 64379067112443679481031436076865576035774324961090552329187772385009765625 = (58547575895903211320230429540237255268751985550301579381346176240889 : Int) * 64379067112443679481031436076865576035774324961090552329187772385009765625 := rfl
  have hBridge19 : (q11EdgeS000G023082P07LogP2 * (q11EdgeS000G023082P07LogY ^ 2)) = q11EdgeS000G023082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P07LogY ^ 2) 2 q11EdgeS000G023082P07LogP2 q11EdgeS000G023082P07LogP3 q11EdgeS000G023082P07LogP2_exact hBridge19
theorem q11EdgeS000G023082P07LogP4_exact : (q11EdgeS000G023082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G023082P07LogP4 := by
  have hBridge1 : q11EdgeS000G023082P07LogP4 = N3.frac (2273414144236742832107419723251828307638150938461834935584044617676753686113647595988245281) (258023684366547012577361050106930318829682701508333031760926309120061693140857083372631988525390625) := rfl
  have hBridge2 : q11EdgeS000G023082P07LogP3 = N3.frac (58547575895903211320230429540237255268751985550301579381346176240889) (64379067112443679481031436076865576035774324961090552329187772385009765625) := rfl
  have hBridge3 : q11EdgeS000G023082P07LogY = N3.frac (-197053802477) (2001969453075) := rfl
  have hInt4 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197053802477 : Int) * (-197053802477 : Int) * (4007881691045414626955625 : Int) = (38830201070644531335529 : Int) * 2001969453075 * 2001969453075 := rfl
  have hBridge8 : (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogY) = N3.frac (38830201070644531335529) (4007881691045414626955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P07LogY ^ 2) = (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogY) := pow_two q11EdgeS000G023082P07LogY
  have hBridge10 : (q11EdgeS000G023082P07LogY ^ 2) = N3.frac (38830201070644531335529) (4007881691045414626955625) := hBridge9.trans hBridge8
  have hInt11 : (64379067112443679481031436076865576035774324961090552329187772385009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (258023684366547012577361050106930318829682701508333031760926309120061693140857083372631988525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58547575895903211320230429540237255268751985550301579381346176240889 : Int) * (38830201070644531335529 : Int) * (258023684366547012577361050106930318829682701508333031760926309120061693140857083372631988525390625 : Int) = (2273414144236742832107419723251828307638150938461834935584044617676753686113647595988245281 : Int) * 64379067112443679481031436076865576035774324961090552329187772385009765625 * 4007881691045414626955625 := rfl
  have hBridge15 : (q11EdgeS000G023082P07LogP3 * (q11EdgeS000G023082P07LogY ^ 2)) = N3.frac (2273414144236742832107419723251828307638150938461834935584044617676753686113647595988245281) (258023684366547012577361050106930318829682701508333031760926309120061693140857083372631988525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (258023684366547012577361050106930318829682701508333031760926309120061693140857083372631988525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (258023684366547012577361050106930318829682701508333031760926309120061693140857083372631988525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2273414144236742832107419723251828307638150938461834935584044617676753686113647595988245281 : Int) * 258023684366547012577361050106930318829682701508333031760926309120061693140857083372631988525390625 = (2273414144236742832107419723251828307638150938461834935584044617676753686113647595988245281 : Int) * 258023684366547012577361050106930318829682701508333031760926309120061693140857083372631988525390625 := rfl
  have hBridge19 : (q11EdgeS000G023082P07LogP3 * (q11EdgeS000G023082P07LogY ^ 2)) = q11EdgeS000G023082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P07LogY ^ 2) 3 q11EdgeS000G023082P07LogP3 q11EdgeS000G023082P07LogP4 q11EdgeS000G023082P07LogP3_exact hBridge19
theorem q11EdgeS000G023082P07LogP5_exact : (q11EdgeS000G023082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G023082P07LogP5 := by
  have hBridge1 : q11EdgeS000G023082P07LogP5 = N3.frac (88277128337559992507207786188683360486524874217395272365917841552267555859711325277873692564424614623548161888649) (1034128400428764753970774736680499254102092000660812125444424155672270923948484583540610022560385625253035225772857666015625) := rfl
  have hBridge2 : q11EdgeS000G023082P07LogP4 = N3.frac (2273414144236742832107419723251828307638150938461834935584044617676753686113647595988245281) (258023684366547012577361050106930318829682701508333031760926309120061693140857083372631988525390625) := rfl
  have hBridge3 : q11EdgeS000G023082P07LogY = N3.frac (-197053802477) (2001969453075) := rfl
  have hInt4 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197053802477 : Int) * (-197053802477 : Int) * (4007881691045414626955625 : Int) = (38830201070644531335529 : Int) * 2001969453075 * 2001969453075 := rfl
  have hBridge8 : (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogY) = N3.frac (38830201070644531335529) (4007881691045414626955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P07LogY ^ 2) = (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogY) := pow_two q11EdgeS000G023082P07LogY
  have hBridge10 : (q11EdgeS000G023082P07LogY ^ 2) = N3.frac (38830201070644531335529) (4007881691045414626955625) := hBridge9.trans hBridge8
  have hInt11 : (258023684366547012577361050106930318829682701508333031760926309120061693140857083372631988525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1034128400428764753970774736680499254102092000660812125444424155672270923948484583540610022560385625253035225772857666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2273414144236742832107419723251828307638150938461834935584044617676753686113647595988245281 : Int) * (38830201070644531335529 : Int) * (1034128400428764753970774736680499254102092000660812125444424155672270923948484583540610022560385625253035225772857666015625 : Int) = (88277128337559992507207786188683360486524874217395272365917841552267555859711325277873692564424614623548161888649 : Int) * 258023684366547012577361050106930318829682701508333031760926309120061693140857083372631988525390625 * 4007881691045414626955625 := rfl
  have hBridge15 : (q11EdgeS000G023082P07LogP4 * (q11EdgeS000G023082P07LogY ^ 2)) = N3.frac (88277128337559992507207786188683360486524874217395272365917841552267555859711325277873692564424614623548161888649) (1034128400428764753970774736680499254102092000660812125444424155672270923948484583540610022560385625253035225772857666015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1034128400428764753970774736680499254102092000660812125444424155672270923948484583540610022560385625253035225772857666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1034128400428764753970774736680499254102092000660812125444424155672270923948484583540610022560385625253035225772857666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88277128337559992507207786188683360486524874217395272365917841552267555859711325277873692564424614623548161888649 : Int) * 1034128400428764753970774736680499254102092000660812125444424155672270923948484583540610022560385625253035225772857666015625 = (88277128337559992507207786188683360486524874217395272365917841552267555859711325277873692564424614623548161888649 : Int) * 1034128400428764753970774736680499254102092000660812125444424155672270923948484583540610022560385625253035225772857666015625 := rfl
  have hBridge19 : (q11EdgeS000G023082P07LogP4 * (q11EdgeS000G023082P07LogY ^ 2)) = q11EdgeS000G023082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P07LogY ^ 2) 4 q11EdgeS000G023082P07LogP4 q11EdgeS000G023082P07LogP5 q11EdgeS000G023082P07LogP4_exact hBridge19
theorem q11EdgeS000G023082P07LogP6_exact : (q11EdgeS000G023082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G023082P07LogP6 := by
  have hBridge1 : q11EdgeS000G023082P07LogP6 = N3.frac (3427818643286546717666644235479973713845953458538396942023420916156645842467619490932605454585726182791560836701908261009174038955510321) (4144664282268527362715277159830422144864846137104656392488417015221840626677834585914279636717399629483654051948998827648748036904394626617431640625) := rfl
  have hBridge2 : q11EdgeS000G023082P07LogP5 = N3.frac (88277128337559992507207786188683360486524874217395272365917841552267555859711325277873692564424614623548161888649) (1034128400428764753970774736680499254102092000660812125444424155672270923948484583540610022560385625253035225772857666015625) := rfl
  have hBridge3 : q11EdgeS000G023082P07LogY = N3.frac (-197053802477) (2001969453075) := rfl
  have hInt4 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197053802477 : Int) * (-197053802477 : Int) * (4007881691045414626955625 : Int) = (38830201070644531335529 : Int) * 2001969453075 * 2001969453075 := rfl
  have hBridge8 : (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogY) = N3.frac (38830201070644531335529) (4007881691045414626955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P07LogY ^ 2) = (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogY) := pow_two q11EdgeS000G023082P07LogY
  have hBridge10 : (q11EdgeS000G023082P07LogY ^ 2) = N3.frac (38830201070644531335529) (4007881691045414626955625) := hBridge9.trans hBridge8
  have hInt11 : (1034128400428764753970774736680499254102092000660812125444424155672270923948484583540610022560385625253035225772857666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4144664282268527362715277159830422144864846137104656392488417015221840626677834585914279636717399629483654051948998827648748036904394626617431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88277128337559992507207786188683360486524874217395272365917841552267555859711325277873692564424614623548161888649 : Int) * (38830201070644531335529 : Int) * (4144664282268527362715277159830422144864846137104656392488417015221840626677834585914279636717399629483654051948998827648748036904394626617431640625 : Int) = (3427818643286546717666644235479973713845953458538396942023420916156645842467619490932605454585726182791560836701908261009174038955510321 : Int) * 1034128400428764753970774736680499254102092000660812125444424155672270923948484583540610022560385625253035225772857666015625 * 4007881691045414626955625 := rfl
  have hBridge15 : (q11EdgeS000G023082P07LogP5 * (q11EdgeS000G023082P07LogY ^ 2)) = N3.frac (3427818643286546717666644235479973713845953458538396942023420916156645842467619490932605454585726182791560836701908261009174038955510321) (4144664282268527362715277159830422144864846137104656392488417015221840626677834585914279636717399629483654051948998827648748036904394626617431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4144664282268527362715277159830422144864846137104656392488417015221840626677834585914279636717399629483654051948998827648748036904394626617431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4144664282268527362715277159830422144864846137104656392488417015221840626677834585914279636717399629483654051948998827648748036904394626617431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3427818643286546717666644235479973713845953458538396942023420916156645842467619490932605454585726182791560836701908261009174038955510321 : Int) * 4144664282268527362715277159830422144864846137104656392488417015221840626677834585914279636717399629483654051948998827648748036904394626617431640625 = (3427818643286546717666644235479973713845953458538396942023420916156645842467619490932605454585726182791560836701908261009174038955510321 : Int) * 4144664282268527362715277159830422144864846137104656392488417015221840626677834585914279636717399629483654051948998827648748036904394626617431640625 := rfl
  have hBridge19 : (q11EdgeS000G023082P07LogP5 * (q11EdgeS000G023082P07LogY ^ 2)) = q11EdgeS000G023082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P07LogY ^ 2) 5 q11EdgeS000G023082P07LogP5 q11EdgeS000G023082P07LogP6 q11EdgeS000G023082P07LogP5_exact hBridge19
def q11EdgeS000G023082P07LogPositive : QI := ⟨((272485233991 : Rat) / 549755813888), ((544970467985 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G023082P07LogPositive_exact : logPos q11EdgeS000G023082P07LogArgument q11EdgeS000G023082P07LogK = q11EdgeS000G023082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G023082P07LogArgument q11EdgeS000G023082P07LogK q11EdgeS000G023082P07LogDown q11EdgeS000G023082P07LogUp q11EdgeS000G023082P07LogY q11EdgeS000G023082P07LogH0 q11EdgeS000G023082P07LogP6 q11EdgeS000G023082P07LogPositive
    q11EdgeS000G023082P07LogDown_exact q11EdgeS000G023082P07LogUp_exact q11EdgeS000G023082P07LogY_exact q11EdgeS000G023082P07LogH0_exact q11EdgeS000G023082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P07LogDown = N3.frac (902457825299) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G023082P07LogUp = N3.frac (225614456325) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G023082P07LogY = N3.frac (-197053802477) (2001969453075) := rfl
  have hBridge7 : q11EdgeS000G023082P07LogH0 = N3.frac (3804121396535261840498016639772244362417453512307358813666485484589466395171810014763366661387337695488868773181980277498508) (3791804134905470764559507367828497265041004002422977793296221904131660054477776806315570082721413959261129161167144775390625) := rfl
  have hBridge8 : q11EdgeS000G023082P07LogP6 = N3.frac (3427818643286546717666644235479973713845953458538396942023420916156645842467619490932605454585726182791560836701908261009174038955510321) (4144664282268527362715277159830422144864846137104656392488417015221840626677834585914279636717399629483654051948998827648748036904394626617431640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (902457825299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902457825298 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G023082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2001969453075 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2001969453074 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-197053802477 : Int) * 1 < (0 : Int) * 2001969453075 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197053802476 rfl
  have hBridge16 : q11EdgeS000G023082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G023082P07LogY) = N3.frac (197053802477) (2001969453075) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-197053802477) (2001969453075))
  have hInt18 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3791804134905470764559507367828497265041004002422977793296221904131660054477776806315570082721413959261129161167144775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7591076050124228823350599058463049520093272100179614827658107766878294562054699537681502044362621611612673077888722354648113250732421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-197053802477 : Int) * (3804121396535261840498016639772244362417453512307358813666485484589466395171810014763366661387337695488868773181980277498508 : Int) * (7591076050124228823350599058463049520093272100179614827658107766878294562054699537681502044362621611612673077888722354648113250732421875 : Int) = (-749616586271388878882971650243939102858785686631544172181800678835080338469015077127750907988547385035759921182775256377900643094204316 : Int) * 2001969453075 * 3791804134905470764559507367828497265041004002422977793296221904131660054477776806315570082721413959261129161167144775390625 := rfl
  have hBridge22 : (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogH0) = N3.frac (-749616586271388878882971650243939102858785686631544172181800678835080338469015077127750907988547385035759921182775256377900643094204316) (7591076050124228823350599058463049520093272100179614827658107766878294562054699537681502044362621611612673077888722354648113250732421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7591076050124228823350599058463049520093272100179614827658107766878294562054699537681502044362621611612673077888722354648113250732421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7591076050124228823350599058463049520093272100179614827658107766878294562054699537681502044362621611612673077888722354648113250732421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-749616586271388878882971650243939102858785686631544172181800678835080338469015077127750907988547385035759921182775256377900643094204316 : Int) * (7591076050124228823350599058463049520093272100179614827658107766878294562054699537681502044362621611612673077888722354648113250732421875 : Int) = (-1499233172542777757765943300487878205717571373263088344363601357670160676938030154255501815977094770071519842365550512755801286188408632 : Int) * 1 * 7591076050124228823350599058463049520093272100179614827658107766878294562054699537681502044362621611612673077888722354648113250732421875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogH0)) = N3.frac (-1499233172542777757765943300487878205717571373263088344363601357670160676938030154255501815977094770071519842365550512755801286188408632) (7591076050124228823350599058463049520093272100179614827658107766878294562054699537681502044362621611612673077888722354648113250732421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4144664282268527362715277159830422144864846137104656392488417015221840626677834585914279636717399629483654051948998827648748036904394626617431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8297491286352611144620775562612749581101444440893435422105838750236192229185039760188129503151742224573598547032844820781780295649970826713268458843231201171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197053802477 : Int) * (3427818643286546717666644235479973713845953458538396942023420916156645842467619490932605454585726182791560836701908261009174038955510321 : Int) * (8297491286352611144620775562612749581101444440893435422105838750236192229185039760188129503151742224573598547032844820781780295649970826713268458843231201171875 : Int) = (675464697861165299014515599509701415497352632824560280133704005920162067832457549434628927766908481087415425577986682593876341757255434185068865117 : Int) * 2001969453075 * 4144664282268527362715277159830422144864846137104656392488417015221840626677834585914279636717399629483654051948998827648748036904394626617431640625 := rfl
  have hBridge32 : ((-q11EdgeS000G023082P07LogY) * q11EdgeS000G023082P07LogP6) = N3.frac (675464697861165299014515599509701415497352632824560280133704005920162067832457549434628927766908481087415425577986682593876341757255434185068865117) (8297491286352611144620775562612749581101444440893435422105838750236192229185039760188129503151742224573598547032844820781780295649970826713268458843231201171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2001969453075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-197053802477 : Int) * (-197053802477 : Int) * (4007881691045414626955625 : Int) = (38830201070644531335529 : Int) * 2001969453075 * 2001969453075 := rfl
  have hBridge37 : (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogY) = N3.frac (38830201070644531335529) (4007881691045414626955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G023082P07LogY ^ 2) = (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogY) := pow_two q11EdgeS000G023082P07LogY
  have hBridge39 : (q11EdgeS000G023082P07LogY ^ 2) = N3.frac (38830201070644531335529) (4007881691045414626955625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4007881691045414626955625 - (38830201070644531335529 : Int) * 1) * (4007881691045414626955625 : Int) = (3969051489974770095620096 : Int) * 1 * 4007881691045414626955625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G023082P07LogY ^ 2)) = N3.frac (3969051489974770095620096) (4007881691045414626955625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8297491286352611144620775562612749581101444440893435422105838750236192229185039760188129503151742224573598547032844820781780295649970826713268458843231201171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4007881691045414626955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8217101374706553538236935004095945511320805669967577402271158545610029277704222673723068119607672406061560548790800660427941195318799892480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3969051489974770095620096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (675464697861165299014515599509701415497352632824560280133704005920162067832457549434628927766908481087415425577986682593876341757255434185068865117 : Int) * 4007881691045414626955625 * (8217101374706553538236935004095945511320805669967577402271158545610029277704222673723068119607672406061560548790800660427941195318799892480000000000000000000000 : Int) = (675464697861165299014515599509701415497352632824560280133704005920162067832457549434628927766908481087415425577986682593876341757255434185068865117 : Int) * 8297491286352611144620775562612749581101444440893435422105838750236192229185039760188129503151742224573598547032844820781780295649970826713268458843231201171875 * (3969051489974770095620096 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G023082P07LogY) * q11EdgeS000G023082P07LogP6) / ((1 : Rat) - (q11EdgeS000G023082P07LogY ^ 2))) = N3.frac (675464697861165299014515599509701415497352632824560280133704005920162067832457549434628927766908481087415425577986682593876341757255434185068865117) (8217101374706553538236935004095945511320805669967577402271158545610029277704222673723068119607672406061560548790800660427941195318799892480000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8217101374706553538236935004095945511320805669967577402271158545610029277704222673723068119607672406061560548790800660427941195318799892480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4108550687353276769118467502047972755660402834983788701135579272805014638852111336861534059803836203030780274395400330213970597659399946240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (675464697861165299014515599509701415497352632824560280133704005920162067832457549434628927766908481087415425577986682593876341757255434185068865117 : Int) * (4108550687353276769118467502047972755660402834983788701135579272805014638852111336861534059803836203030780274395400330213970597659399946240000000000000000000000 : Int) = (675464697861165299014515599509701415497352632824560280133704005920162067832457549434628927766908481087415425577986682593876341757255434185068865117 : Int) * 1 * 8217101374706553538236935004095945511320805669967577402271158545610029277704222673723068119607672406061560548790800660427941195318799892480000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G023082P07LogY) * q11EdgeS000G023082P07LogP6) / ((1 : Rat) - (q11EdgeS000G023082P07LogY ^ 2)))) = N3.frac (675464697861165299014515599509701415497352632824560280133704005920162067832457549434628927766908481087415425577986682593876341757255434185068865117) (4108550687353276769118467502047972755660402834983788701135579272805014638852111336861534059803836203030780274395400330213970597659399946240000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G023082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G023082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G023082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G023082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((225614456325 : Int) * 1099511627776 - (902457825299 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G023082P07LogUp - q11EdgeS000G023082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902457825299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (902457825299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (902457825299 : Int) = (1 : Int) * 1099511627776 * (902457825299 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G023082P07LogUp - q11EdgeS000G023082P07LogDown) / q11EdgeS000G023082P07LogDown) = N3.frac (1) (902457825299) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7591076050124228823350599058463049520093272100179614827658107766878294562054699537681502044362621611612673077888722354648113250732421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4108550687353276769118467502047972755660402834983788701135579272805014638852111336861534059803836203030780274395400330213970597659399946240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (9038811512177208892060628504505540062452886236964335142498274400171032205474644941095374931568439646667716603669880726470735314850679881728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1499233172542777757765943300487878205717571373263088344363601357670160676938030154255501815977094770071519842365550512755801286188408632 : Int) * 4108550687353276769118467502047972755660402834983788701135579272805014638852111336861534059803836203030780274395400330213970597659399946240000000000000000000000 - (675464697861165299014515599509701415497352632824560280133704005920162067832457549434628927766908481087415425577986682593876341757255434185068865117 : Int) * 7591076050124228823350599058463049520093272100179614827658107766878294562054699537681502044362621611612673077888722354648113250732421875) * (9038811512177208892060628504505540062452886236964335142498274400171032205474644941095374931568439646667716603669880726470735314850679881728000000000000000000000 : Int) = (-1785160097191640113919297142703872716553357723406708224733958317546340522497494294654636332663503251544796190986627711047506107067305915254927463697331395223859 : Int) * 7591076050124228823350599058463049520093272100179614827658107766878294562054699537681502044362621611612673077888722354648113250732421875 * 4108550687353276769118467502047972755660402834983788701135579272805014638852111336861534059803836203030780274395400330213970597659399946240000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082P07LogY) * q11EdgeS000G023082P07LogP6) / ((1 : Rat) - (q11EdgeS000G023082P07LogY ^ 2))))) = N3.frac (-1785160097191640113919297142703872716553357723406708224733958317546340522497494294654636332663503251544796190986627711047506107067305915254927463697331395223859) (9038811512177208892060628504505540062452886236964335142498274400171032205474644941095374931568439646667716603669880726470735314850679881728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G023082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (9038811512177208892060628504505540062452886236964335142498274400171032205474644941095374931568439646667716603669880726470735314850679881728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (9038811512177208892060628504505540062452886236964335142498274400171032205474644941095374931568439646667716603669880726470735314850679881728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1785160097191640113919297142703872716553357723406708224733958317546340522497494294654636332663503251544796190986627711047506107067305915254927463697331395223859 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 9038811512177208892060628504505540062452886236964335142498274400171032205474644941095374931568439646667716603669880726470735314850679881728000000000000000000000) * (9038811512177208892060628504505540062452886236964335142498274400171032205474644941095374931568439646667716603669880726470735314850679881728000000000000000000000 : Int) = (4480066618086767998831460790622092054791728863466803327805314161958285013808775113781660895085717121507843108951572492068835150054995594117142124869670529408717 : Int) * 9038811512177208892060628504505540062452886236964335142498274400171032205474644941095374931568439646667716603669880726470735314850679881728000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082P07LogY) * q11EdgeS000G023082P07LogP6) / ((1 : Rat) - (q11EdgeS000G023082P07LogY ^ 2))))) + ((q11EdgeS000G023082P07LogK : Rat) * L2.lo)) = N3.frac (4480066618086767998831460790622092054791728863466803327805314161958285013808775113781660895085717121507843108951572492068835150054995594117142124869670529408717) (9038811512177208892060628504505540062452886236964335142498274400171032205474644941095374931568439646667716603669880726470735314850679881728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7591076050124228823350599058463049520093272100179614827658107766878294562054699537681502044362621611612673077888722354648113250732421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4108550687353276769118467502047972755660402834983788701135579272805014638852111336861534059803836203030780274395400330213970597659399946240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (45194057560886044460303142522527700312264431184821675712491372000855161027373224705476874657842198233338583018349403632353676574253399408640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1499233172542777757765943300487878205717571373263088344363601357670160676938030154255501815977094770071519842365550512755801286188408632 : Int) * 4108550687353276769118467502047972755660402834983788701135579272805014638852111336861534059803836203030780274395400330213970597659399946240000000000000000000000 + (675464697861165299014515599509701415497352632824560280133704005920162067832457549434628927766908481087415425577986682593876341757255434185068865117 : Int) * 7591076050124228823350599058463049520093272100179614827658107766878294562054699537681502044362621611612673077888722354648113250732421875) * (45194057560886044460303142522527700312264431184821675712491372000855161027373224705476874657842198233338583018349403632353676574253399408640000000000000000000000 : Int) = (-8925800485943340346243540076941044239577575185892599365747651261568761124357227907780867597229954421313108968349215415874814828319464296755977698934585461086721 : Int) * 7591076050124228823350599058463049520093272100179614827658107766878294562054699537681502044362621611612673077888722354648113250732421875 * 4108550687353276769118467502047972755660402834983788701135579272805014638852111336861534059803836203030780274395400330213970597659399946240000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082P07LogY) * q11EdgeS000G023082P07LogP6) / ((1 : Rat) - (q11EdgeS000G023082P07LogY ^ 2))))) = N3.frac (-8925800485943340346243540076941044239577575185892599365747651261568761124357227907780867597229954421313108968349215415874814828319464296755977698934585461086721) (45194057560886044460303142522527700312264431184821675712491372000855161027373224705476874657842198233338583018349403632353676574253399408640000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (45194057560886044460303142522527700312264431184821675712491372000855161027373224705476874657842198233338583018349403632353676574253399408640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902457825299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (45194057560886044460303142522527700312264431184821675712491372000855161027373224705476874657842198233338583018349403632353676574253399408640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8925800485943340346243540076941044239577575185892599365747651261568761124357227907780867597229954421313108968349215415874814828319464296755977698934585461086721 : Int) * 902457825299 + (1 : Int) * 45194057560886044460303142522527700312264431184821675712491372000855161027373224705476874657842198233338583018349403632353676574253399408640000000000000000000000) * (45194057560886044460303142522527700312264431184821675712491372000855161027373224705476874657842198233338583018349403632353676574253399408640000000000000000000000 : Int) = (-8925800485893261487936879080537570753602882542493079470390363814921974693696641615828822166838993723542058061233645376033015061422151897395977698934585461086721 : Int) * 45194057560886044460303142522527700312264431184821675712491372000855161027373224705476874657842198233338583018349403632353676574253399408640000000000000000000000 * 902457825299 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082P07LogY) * q11EdgeS000G023082P07LogP6) / ((1 : Rat) - (q11EdgeS000G023082P07LogY ^ 2))))) + ((q11EdgeS000G023082P07LogUp - q11EdgeS000G023082P07LogDown) / q11EdgeS000G023082P07LogDown)) = N3.frac (-8925800485893261487936879080537570753602882542493079470390363814921974693696641615828822166838993723542058061233645376033015061422151897395977698934585461086721) (45194057560886044460303142522527700312264431184821675712491372000855161027373224705476874657842198233338583018349403632353676574253399408640000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G023082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (45194057560886044460303142522527700312264431184821675712491372000855161027373224705476874657842198233338583018349403632353676574253399408640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (45194057560886044460303142522527700312264431184821675712491372000855161027373224705476874657842198233338583018349403632353676574253399408640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8925800485893261487936879080537570753602882542493079470390363814921974693696641615828822166838993723542058061233645376033015061422151897395977698934585461086721 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 45194057560886044460303142522527700312264431184821675712491372000855161027373224705476874657842198233338583018349403632353676574253399408640000000000000000000000) * (45194057560886044460303142522527700312264431184821675712491372000855161027373224705476874657842198233338583018349403632353676574253399408640000000000000000000000 : Int) = (22400333090498779075862104643653139147582853534397005992618263013785974663547196798353519132934481366426615313115197837782029807207705053096723920474677561484799 : Int) * 45194057560886044460303142522527700312264431184821675712491372000855161027373224705476874657842198233338583018349403632353676574253399408640000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082P07LogY) * q11EdgeS000G023082P07LogP6) / ((1 : Rat) - (q11EdgeS000G023082P07LogY ^ 2))))) + ((q11EdgeS000G023082P07LogUp - q11EdgeS000G023082P07LogDown) / q11EdgeS000G023082P07LogDown)) + ((q11EdgeS000G023082P07LogK : Rat) * L2.hi)) = N3.frac (22400333090498779075862104643653139147582853534397005992618263013785974663547196798353519132934481366426615313115197837782029807207705053096723920474677561484799) (45194057560886044460303142522527700312264431184821675712491372000855161027373224705476874657842198233338583018349403632353676574253399408640000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (9038811512177208892060628504505540062452886236964335142498274400171032205474644941095374931568439646667716603669880726470735314850679881728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (544970467982 : Int) * 9038811512177208892060628504505540062452886236964335142498274400171032205474644941095374931568439646667716603669880726470735314850679881728000000000000000000000 ≤ (4480066618086767998831460790622092054791728863466803327805314161958285013808775113781660895085717121507843108951572492068835150054995594117142124869670529408717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5198983581193079359383387483971463946566715843701439349161489484722126962758281659938211811333511920841469366591025915344292012066576507694895642994107473723392 rfl
  have hInt115 : (4480066618086767998831460790622092054791728863466803327805314161958285013808775113781660895085717121507843108951572492068835150054995594117142124869670529408717 : Int) * 1099511627776 < ((544970467982 : Int)+1) * 9038811512177208892060628504505540062452886236964335142498274400171032205474644941095374931568439646667716603669880726470735314850679881728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3839827930984129532677241020534076115886170393262895793336784915448905242716363281157163120234927725826247237078854811126443302784103374033104357005892526276607 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082P07LogY) * q11EdgeS000G023082P07LogP6) / ((1 : Rat) - (q11EdgeS000G023082P07LogY ^ 2))))) + ((q11EdgeS000G023082P07LogK : Rat) * L2.lo))) = N3.frac (544970467982) 1099511627776 := root129_rdn_cert (544970467982 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (45194057560886044460303142522527700312264431184821675712491372000855161027373224705476874657842198233338583018349403632353676574253399408640000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((544970467985 : Int)-1) * 45194057560886044460303142522527700312264431184821675712491372000855161027373224705476874657842198233338583018349403632353676574253399408640000000000000000000000 < (22400333090498779075862104643653139147582853534397005992618263013785974663547196798353519132934481366426615313115197837782029807207705053096723920474677561484799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7008078215717376248540349513002387882014654941023372605240977506207779984570508376779091912242901140149339272902580730442239130269774392229100216893671970177023 rfl
  have hInt119 : (22400333090498779075862104643653139147582853534397005992618263013785974663547196798353519132934481366426615313115197837782029807207705053096723920474677561484799 : Int) * 1099511627776 ≤ (544970467985 : Int) * 45194057560886044460303142522527700312264431184821675712491372000855161027373224705476874657842198233338583018349403632353676574253399408640000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38185979345168668211762793009525312430249776243798303107250394494647381042802716328697782745599297093189243745446822901911437443983625016410899783106328029822976 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082P07LogY) * q11EdgeS000G023082P07LogP6) / ((1 : Rat) - (q11EdgeS000G023082P07LogY ^ 2))))) + ((q11EdgeS000G023082P07LogUp - q11EdgeS000G023082P07LogDown) / q11EdgeS000G023082P07LogDown)) + ((q11EdgeS000G023082P07LogK : Rat) * L2.hi))) = N3.frac (544970467985) 1099511627776 := root129_rup_cert (544970467985 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G023082P07LogPositive.lo = N3.frac (272485233991) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G023082P07LogPositive.hi = N3.frac (544970467985) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (544970467982 : Int) * 549755813888 = (272485233991 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082P07LogY) * q11EdgeS000G023082P07LogP6) / ((1 : Rat) - (q11EdgeS000G023082P07LogY ^ 2))))) + ((q11EdgeS000G023082P07LogK : Rat) * L2.lo))) = q11EdgeS000G023082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (544970467985 : Int) * 1099511627776 = (544970467985 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G023082P07LogY * q11EdgeS000G023082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082P07LogY) * q11EdgeS000G023082P07LogP6) / ((1 : Rat) - (q11EdgeS000G023082P07LogY ^ 2))))) + ((q11EdgeS000G023082P07LogUp - q11EdgeS000G023082P07LogDown) / q11EdgeS000G023082P07LogDown)) + ((q11EdgeS000G023082P07LogK : Rat) * L2.hi))) = q11EdgeS000G023082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G023082P07LogValue : QI := ⟨((272485233991 : Rat) / 549755813888), ((544970467985 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G023082P07LogValue_exact : logI q11EdgeS000G023082P07LogArgument = q11EdgeS000G023082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G023082P07LogArgument q11EdgeS000G023082P07LogK q11EdgeS000G023082P07LogPositive q11EdgeS000G023082P07LogValue q11EdgeS000G023082P07LogK_exact q11EdgeS000G023082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P07LogArgument = N3.frac (40103228230983168707348332677459617729449) (24429931524334586631154955957691937890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24429931524334586631154955957691937890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24429931524334586631154955957691937890624 rfl
  have hInt7 : (0 : Int) * 24429931524334586631154955957691937890625 < (40103228230983168707348332677459617729449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40103228230983168707348332677459617729448 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G023082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G023082P07LogPositive.lo = N3.frac (272485233991) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G023082P07LogPositive.hi = N3.frac (544970467985) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G023082P07LogValue.lo = N3.frac (272485233991) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G023082P07LogValue.hi = N3.frac (544970467985) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (272485233991 : Int) * 549755813888 = (272485233991 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G023082P07LogPositive.lo = q11EdgeS000G023082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (544970467985 : Int) * 1099511627776 = (544970467985 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G023082P07LogPositive.hi = q11EdgeS000G023082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G023082P07AtanMagnitude : Rat := ((200154004743857237107 : Rat) / 6450008990625000000)
def q11EdgeS000G023082P07AtanReduced : Rat := ((6450008990625000000 : Rat) / 200154004743857237107)
def q11EdgeS000G023082P07AtanRatio : Rat := ((6450008990625000000 : Rat) / 200154004743857237107)
def q11EdgeS000G023082P07AtanDown : Rat := ((35432015929 : Rat) / 1099511627776)
def q11EdgeS000G023082P07AtanUp : Rat := ((17716007965 : Rat) / 549755813888)
def q11EdgeS000G023082P07AtanIndex : Nat := 0
theorem q11EdgeS000G023082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G023082P07AtanArgument = q11EdgeS000G023082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G023082P07AtanArgument = N3.frac (200154004743857237107) (6450008990625000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6450008990625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6450008990624999999 rfl
  have hInt5 : (0 : Int) * 6450008990625000000 ≤ (200154004743857237107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200154004743857237107 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G023082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G023082P07AtanMagnitude = N3.frac (200154004743857237107) (6450008990625000000) := rfl
  have hInt8 : (6450008990625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6450008990625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200154004743857237107 : Int) * 6450008990625000000 = (200154004743857237107 : Int) * 6450008990625000000 := rfl
  have hBridge11 : q11EdgeS000G023082P07AtanArgument = q11EdgeS000G023082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G023082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G023082P07AtanMagnitude = q11EdgeS000G023082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G023082P07AtanMagnitude = N3.frac (200154004743857237107) (6450008990625000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6450008990625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6450008990624999999 rfl
  have hInt5 : (1 : Int) * 6450008990625000000 < (200154004743857237107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193703995753232237106 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G023082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6450008990625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (200154004743857237107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200154004743857237107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6450008990625000000 * (200154004743857237107 : Int) = (6450008990625000000 : Int) * 1 * (200154004743857237107 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G023082P07AtanMagnitude) = N3.frac (6450008990625000000) (200154004743857237107) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G023082P07AtanReduced = N3.frac (6450008990625000000) (200154004743857237107) := rfl
  have hInt14 : (200154004743857237107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (200154004743857237107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6450008990625000000 : Int) * 200154004743857237107 = (6450008990625000000 : Int) * 200154004743857237107 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G023082P07AtanMagnitude) = q11EdgeS000G023082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G023082P07AtanIndex_exact : atIdx q11EdgeS000G023082P07AtanReduced = q11EdgeS000G023082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G023082P07AtanReduced = N3.frac (6450008990625000000) (200154004743857237107) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (200154004743857237107 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200154004743857237106 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (6450008990625000000 : Int) * 8 < (1 : Int) * 200154004743857237107 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148553932818857237106 rfl
  have hBridge13 : q11EdgeS000G023082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G023082P07AtanIndex]
theorem q11EdgeS000G023082P07AtanRatio_exact : (q11EdgeS000G023082P07AtanReduced - (q11EdgeS000G023082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G023082P07AtanReduced * ((q11EdgeS000G023082P07AtanIndex : Rat) / 4)) = q11EdgeS000G023082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G023082P07AtanReduced = N3.frac (6450008990625000000) (200154004743857237107) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G023082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G023082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G023082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G023082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (200154004743857237107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (200154004743857237107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6450008990625000000 : Int) * 1 - (0 : Int) * 200154004743857237107) * (200154004743857237107 : Int) = (6450008990625000000 : Int) * 200154004743857237107 * 1 := rfl
  have hBridge16 : (q11EdgeS000G023082P07AtanReduced - ((q11EdgeS000G023082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (6450008990625000000) (200154004743857237107) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (200154004743857237107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6450008990625000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 200154004743857237107 * 1 := rfl
  have hBridge22 : (q11EdgeS000G023082P07AtanReduced * ((q11EdgeS000G023082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G023082P07AtanReduced * ((q11EdgeS000G023082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (200154004743857237107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (200154004743857237107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (6450008990625000000 : Int) * 1 * (200154004743857237107 : Int) = (6450008990625000000 : Int) * 200154004743857237107 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G023082P07AtanReduced - ((q11EdgeS000G023082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G023082P07AtanReduced * ((q11EdgeS000G023082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (6450008990625000000) (200154004743857237107) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G023082P07AtanRatio = N3.frac (6450008990625000000) (200154004743857237107) := rfl
  have hInt35 : (200154004743857237107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (200154004743857237107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (6450008990625000000 : Int) * 200154004743857237107 = (6450008990625000000 : Int) * 200154004743857237107 := rfl
  have hBridge38 : ((q11EdgeS000G023082P07AtanReduced - ((q11EdgeS000G023082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G023082P07AtanReduced * ((q11EdgeS000G023082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G023082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G023082P07AtanDown_exact : rdn q11EdgeS000G023082P07AtanRatio = q11EdgeS000G023082P07AtanDown := by
  have hBridge1 : q11EdgeS000G023082P07AtanRatio = N3.frac (6450008990625000000) (200154004743857237107) := rfl
  have hInt2 : 0 < (200154004743857237107 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (35432015929 : Int) * 200154004743857237107 ≤ (6450008990625000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114437283522846122597 rfl
  have hInt4 : (6450008990625000000 : Int) * 1099511627776 < ((35432015929 : Int)+1) * 200154004743857237107 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85716721221011114509 rfl
  have hBridge5 : (rdn q11EdgeS000G023082P07AtanRatio) = N3.frac (35432015929) 1099511627776 := root129_rdn_cert (35432015929 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G023082P07AtanDown = N3.frac (35432015929) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35432015929 : Int) * 1099511627776 = (35432015929 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G023082P07AtanRatio) = q11EdgeS000G023082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G023082P07AtanUp_exact : rup q11EdgeS000G023082P07AtanRatio = q11EdgeS000G023082P07AtanUp := by
  have hBridge1 : q11EdgeS000G023082P07AtanRatio = N3.frac (6450008990625000000) (200154004743857237107) := rfl
  have hInt2 : 0 < (200154004743857237107 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((35432015930 : Int)-1) * 200154004743857237107 < (6450008990625000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114437283522846122596 rfl
  have hInt4 : (6450008990625000000 : Int) * 1099511627776 ≤ (35432015930 : Int) * 200154004743857237107 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85716721221011114510 rfl
  have hBridge5 : (rup q11EdgeS000G023082P07AtanRatio) = N3.frac (35432015930) 1099511627776 := root129_rup_cert (35432015930 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G023082P07AtanUp = N3.frac (17716007965) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35432015930 : Int) * 549755813888 = (17716007965 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G023082P07AtanRatio) = q11EdgeS000G023082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G023082P07AtanH0 : Rat := ((8944400534053483563680985577941081386306092267433924771469886685944626369738151956427605656619280007454501723505027323707893 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G023082P07AtanH1 : Rat := ((2465528988640484940137422909180371043419772297003836041239325310936437584117718246500220380700198267 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G023082P07AtanH2 : Rat := ((1223517518032424441922871303258064071036144326051321184810359486073292726293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G023082P07AtanH3 : Rat := ((144571897025060532034026011250488186715923614524895 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G023082P07AtanH4 : Rat := ((13286885165985784734170567 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G023082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G023082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G023082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G023082P07AtanP1 : Rat := ((1255427752792909733041 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G023082P07AtanP2 : Rat := ((1576098842482655272009871352415149887107681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G023082P07AtanP3 : Rat := ((1978678227997506119569452615173929727074899867353664629330587921 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G023082P07AtanP4 : Rat := ((2484087561275165794832862613819906185223675001774762218197613790874944278975689197761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G023082P07AtanP5 : Rat := ((3118592464792500852295474366916708627304025215234054586456535684884652352385582422254139613997661964921201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G023082P07AtanP6 : Rat := ((3915167529951350810177687466484236235539684116470621500276385029061792846108523373189374086222064472668955163973980991511102241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G023082P07AtanH6_exact : hsum (-q11EdgeS000G023082P07AtanDown ^ 2) 6 0 = q11EdgeS000G023082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G023082P07AtanDown = N3.frac (35432015929) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35432015929 : Int) * (35432015929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1255427752792909733041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanDown) = N3.frac (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P07AtanDown ^ 2) = (q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanDown) := pow_two q11EdgeS000G023082P07AtanDown
  have hBridge8 : (q11EdgeS000G023082P07AtanDown ^ 2) = N3.frac (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P07AtanDown ^ 2)) = N3.frac (-1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G023082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G023082P07AtanH5_exact : hsum (-q11EdgeS000G023082P07AtanDown ^ 2) 5 1 = q11EdgeS000G023082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G023082P07AtanDown = N3.frac (35432015929) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35432015929 : Int) * (35432015929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1255427752792909733041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanDown) = N3.frac (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P07AtanDown ^ 2) = (q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanDown) := pow_two q11EdgeS000G023082P07AtanDown
  have hBridge8 : (q11EdgeS000G023082P07AtanDown ^ 2) = N3.frac (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P07AtanDown ^ 2)) = N3.frac (-1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1255427752792909733041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P07AtanDown ^ 2)) * q11EdgeS000G023082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G023082P07AtanDown ^ 2)) * q11EdgeS000G023082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G023082P07AtanDown ^ 2)) * q11EdgeS000G023082P07AtanH6)) = q11EdgeS000G023082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P07AtanDown ^ 2) 5 0 q11EdgeS000G023082P07AtanH6 q11EdgeS000G023082P07AtanH5 q11EdgeS000G023082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e51bd0f5672bfcb1 : q11EdgeS000G023082P07AtanH4 = N3.frac (13286885165985784734170567) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G023082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P07AtanH4_exact : hsum (-q11EdgeS000G023082P07AtanDown ^ 2) 4 2 = q11EdgeS000G023082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G023082P07AtanDown = N3.frac (35432015929) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35432015929 : Int) * (35432015929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1255427752792909733041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanDown) = N3.frac (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P07AtanDown ^ 2) = (q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanDown) := pow_two q11EdgeS000G023082P07AtanDown
  have hBridge8 : (q11EdgeS000G023082P07AtanDown ^ 2) = N3.frac (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P07AtanDown ^ 2)) = N3.frac (-1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P07AtanH4 = N3.frac (13286885165985784734170567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e51bd0f5672bfcb1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1255427752792909733041 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1255427752792909733041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P07AtanDown ^ 2)) * q11EdgeS000G023082P07AtanH5) = N3.frac (-1255427752792909733041) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1255427752792909733041 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13286885165985784734170567 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G023082P07AtanDown ^ 2)) * q11EdgeS000G023082P07AtanH5)) = N3.frac (13286885165985784734170567) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13286885165985784734170567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13286885165985784734170567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G023082P07AtanDown ^ 2)) * q11EdgeS000G023082P07AtanH5)) = q11EdgeS000G023082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P07AtanDown ^ 2) 4 1 q11EdgeS000G023082P07AtanH5 q11EdgeS000G023082P07AtanH4 q11EdgeS000G023082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_be1671538ab3d71d : q11EdgeS000G023082P07AtanH3 = N3.frac (144571897025060532034026011250488186715923614524895) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G023082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P07AtanH3_exact : hsum (-q11EdgeS000G023082P07AtanDown ^ 2) 3 3 = q11EdgeS000G023082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G023082P07AtanDown = N3.frac (35432015929) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35432015929 : Int) * (35432015929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1255427752792909733041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanDown) = N3.frac (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P07AtanDown ^ 2) = (q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanDown) := pow_two q11EdgeS000G023082P07AtanDown
  have hBridge8 : (q11EdgeS000G023082P07AtanDown ^ 2) = N3.frac (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P07AtanDown ^ 2)) = N3.frac (-1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P07AtanH3 = N3.frac (144571897025060532034026011250488186715923614524895) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_be1671538ab3d71d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P07AtanH4 = N3.frac (13286885165985784734170567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e51bd0f5672bfcb1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1255427752792909733041 : Int) * (13286885165985784734170567 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-16680724385550981162683884060547461430529604247 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P07AtanDown ^ 2)) * q11EdgeS000G023082P07AtanH4) = N3.frac (-16680724385550981162683884060547461430529604247) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-16680724385550981162683884060547461430529604247 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144571897025060532034026011250488186715923614524895 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G023082P07AtanDown ^ 2)) * q11EdgeS000G023082P07AtanH4)) = N3.frac (144571897025060532034026011250488186715923614524895) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144571897025060532034026011250488186715923614524895 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144571897025060532034026011250488186715923614524895 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G023082P07AtanDown ^ 2)) * q11EdgeS000G023082P07AtanH4)) = q11EdgeS000G023082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P07AtanDown ^ 2) 3 2 q11EdgeS000G023082P07AtanH4 q11EdgeS000G023082P07AtanH3 q11EdgeS000G023082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2ceb81391663a0e8 : q11EdgeS000G023082P07AtanH2 = N3.frac (1223517518032424441922871303258064071036144326051321184810359486073292726293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G023082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P07AtanH2_exact : hsum (-q11EdgeS000G023082P07AtanDown ^ 2) 2 4 = q11EdgeS000G023082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G023082P07AtanDown = N3.frac (35432015929) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35432015929 : Int) * (35432015929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1255427752792909733041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanDown) = N3.frac (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P07AtanDown ^ 2) = (q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanDown) := pow_two q11EdgeS000G023082P07AtanDown
  have hBridge8 : (q11EdgeS000G023082P07AtanDown ^ 2) = N3.frac (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P07AtanDown ^ 2)) = N3.frac (-1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P07AtanH2 = N3.frac (1223517518032424441922871303258064071036144326051321184810359486073292726293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2ceb81391663a0e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P07AtanH3 = N3.frac (144571897025060532034026011250488186715923614524895) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_be1671538ab3d71d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1255427752792909733041 : Int) * (144571897025060532034026011250488186715923614524895 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-181499571799179695670772951355692086460402896696550633582722284498555695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P07AtanDown ^ 2)) * q11EdgeS000G023082P07AtanH3) = N3.frac (-181499571799179695670772951355692086460402896696550633582722284498555695) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-181499571799179695670772951355692086460402896696550633582722284498555695 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223517518032424441922871303258064071036144326051321184810359486073292726293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G023082P07AtanDown ^ 2)) * q11EdgeS000G023082P07AtanH3)) = N3.frac (1223517518032424441922871303258064071036144326051321184810359486073292726293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223517518032424441922871303258064071036144326051321184810359486073292726293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223517518032424441922871303258064071036144326051321184810359486073292726293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G023082P07AtanDown ^ 2)) * q11EdgeS000G023082P07AtanH3)) = q11EdgeS000G023082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P07AtanDown ^ 2) 2 3 q11EdgeS000G023082P07AtanH3 q11EdgeS000G023082P07AtanH2 q11EdgeS000G023082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6e496b63e8c1de3f : q11EdgeS000G023082P07AtanH1 = N3.frac (2465528988640484940137422909180371043419772297003836041239325310936437584117718246500220380700198267) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G023082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P07AtanH1_exact : hsum (-q11EdgeS000G023082P07AtanDown ^ 2) 1 5 = q11EdgeS000G023082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G023082P07AtanDown = N3.frac (35432015929) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35432015929 : Int) * (35432015929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1255427752792909733041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanDown) = N3.frac (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P07AtanDown ^ 2) = (q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanDown) := pow_two q11EdgeS000G023082P07AtanDown
  have hBridge8 : (q11EdgeS000G023082P07AtanDown ^ 2) = N3.frac (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P07AtanDown ^ 2)) = N3.frac (-1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P07AtanH1 = N3.frac (2465528988640484940137422909180371043419772297003836041239325310936437584117718246500220380700198267) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6e496b63e8c1de3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P07AtanH2 = N3.frac (1223517518032424441922871303258064071036144326051321184810359486073292726293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2ceb81391663a0e8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1255427752792909733041 : Int) * (1223517518032424441922871303258064071036144326051321184810359486073292726293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1536037848166205028827161445461648946351426318097908049507746098226199158921588776300829711547013 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P07AtanDown ^ 2)) * q11EdgeS000G023082P07AtanH2) = N3.frac (-1536037848166205028827161445461648946351426318097908049507746098226199158921588776300829711547013) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1536037848166205028827161445461648946351426318097908049507746098226199158921588776300829711547013 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465528988640484940137422909180371043419772297003836041239325310936437584117718246500220380700198267 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G023082P07AtanDown ^ 2)) * q11EdgeS000G023082P07AtanH2)) = N3.frac (2465528988640484940137422909180371043419772297003836041239325310936437584117718246500220380700198267) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465528988640484940137422909180371043419772297003836041239325310936437584117718246500220380700198267 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465528988640484940137422909180371043419772297003836041239325310936437584117718246500220380700198267 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G023082P07AtanDown ^ 2)) * q11EdgeS000G023082P07AtanH2)) = q11EdgeS000G023082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P07AtanDown ^ 2) 1 4 q11EdgeS000G023082P07AtanH2 q11EdgeS000G023082P07AtanH1 q11EdgeS000G023082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_11a3758d9cc331ce : q11EdgeS000G023082P07AtanH0 = N3.frac (8944400534053483563680985577941081386306092267433924771469886685944626369738151956427605656619280007454501723505027323707893) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G023082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P07AtanH0_exact : hsum (-q11EdgeS000G023082P07AtanDown ^ 2) 0 6 = q11EdgeS000G023082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G023082P07AtanDown = N3.frac (35432015929) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35432015929 : Int) * (35432015929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1255427752792909733041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanDown) = N3.frac (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P07AtanDown ^ 2) = (q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanDown) := pow_two q11EdgeS000G023082P07AtanDown
  have hBridge8 : (q11EdgeS000G023082P07AtanDown ^ 2) = N3.frac (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P07AtanDown ^ 2)) = N3.frac (-1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P07AtanH0 = N3.frac (8944400534053483563680985577941081386306092267433924771469886685944626369738151956427605656619280007454501723505027323707893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_11a3758d9cc331ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P07AtanH1 = N3.frac (2465528988640484940137422909180371043419772297003836041239325310936437584117718246500220380700198267) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6e496b63e8c1de3f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1255427752792909733041 : Int) * (2465528988640484940137422909180371043419772297003836041239325310936437584117718246500220380700198267 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3095293517654699476774353049354758246338304719334700488347984468717640550202782964115492496397578470902767380542740839947 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P07AtanDown ^ 2)) * q11EdgeS000G023082P07AtanH1) = N3.frac (-3095293517654699476774353049354758246338304719334700488347984468717640550202782964115492496397578470902767380542740839947) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3095293517654699476774353049354758246338304719334700488347984468717640550202782964115492496397578470902767380542740839947 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944400534053483563680985577941081386306092267433924771469886685944626369738151956427605656619280007454501723505027323707893 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G023082P07AtanDown ^ 2)) * q11EdgeS000G023082P07AtanH1)) = N3.frac (8944400534053483563680985577941081386306092267433924771469886685944626369738151956427605656619280007454501723505027323707893) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944400534053483563680985577941081386306092267433924771469886685944626369738151956427605656619280007454501723505027323707893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944400534053483563680985577941081386306092267433924771469886685944626369738151956427605656619280007454501723505027323707893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G023082P07AtanDown ^ 2)) * q11EdgeS000G023082P07AtanH1)) = q11EdgeS000G023082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P07AtanDown ^ 2) 0 5 q11EdgeS000G023082P07AtanH1 q11EdgeS000G023082P07AtanH0 q11EdgeS000G023082P07AtanH1_exact hBridge33
theorem q11EdgeS000G023082P07AtanP0_exact : (q11EdgeS000G023082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G023082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G023082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G023082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c02f926525158d0a : q11EdgeS000G023082P07AtanP1 = N3.frac (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G023082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P07AtanP1_exact : (q11EdgeS000G023082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G023082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G023082P07AtanP1 = N3.frac (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c02f926525158d0a
  have hBridge2 : q11EdgeS000G023082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G023082P07AtanDown = N3.frac (35432015929) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35432015929 : Int) * (35432015929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1255427752792909733041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanDown) = N3.frac (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P07AtanDown ^ 2) = (q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanDown) := pow_two q11EdgeS000G023082P07AtanDown
  have hBridge10 : (q11EdgeS000G023082P07AtanDown ^ 2) = N3.frac (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1255427752792909733041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1255427752792909733041 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P07AtanP0 * (q11EdgeS000G023082P07AtanDown ^ 2)) = N3.frac (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1255427752792909733041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1255427752792909733041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P07AtanP0 * (q11EdgeS000G023082P07AtanDown ^ 2)) = q11EdgeS000G023082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P07AtanDown ^ 2) 0 q11EdgeS000G023082P07AtanP0 q11EdgeS000G023082P07AtanP1 q11EdgeS000G023082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_79ea68cb3cb61b31 : q11EdgeS000G023082P07AtanP2 = N3.frac (1576098842482655272009871352415149887107681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G023082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P07AtanP2_exact : (q11EdgeS000G023082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G023082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G023082P07AtanP2 = N3.frac (1576098842482655272009871352415149887107681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_79ea68cb3cb61b31
  have hBridge2 : q11EdgeS000G023082P07AtanP1 = N3.frac (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c02f926525158d0a
  have hBridge3 : q11EdgeS000G023082P07AtanDown = N3.frac (35432015929) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35432015929 : Int) * (35432015929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1255427752792909733041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanDown) = N3.frac (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P07AtanDown ^ 2) = (q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanDown) := pow_two q11EdgeS000G023082P07AtanDown
  have hBridge10 : (q11EdgeS000G023082P07AtanDown ^ 2) = N3.frac (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1255427752792909733041 : Int) * (1255427752792909733041 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1576098842482655272009871352415149887107681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P07AtanP1 * (q11EdgeS000G023082P07AtanDown ^ 2)) = N3.frac (1576098842482655272009871352415149887107681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1576098842482655272009871352415149887107681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1576098842482655272009871352415149887107681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P07AtanP1 * (q11EdgeS000G023082P07AtanDown ^ 2)) = q11EdgeS000G023082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P07AtanDown ^ 2) 1 q11EdgeS000G023082P07AtanP1 q11EdgeS000G023082P07AtanP2 q11EdgeS000G023082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e0fc8a2330f90690 : q11EdgeS000G023082P07AtanP3 = N3.frac (1978678227997506119569452615173929727074899867353664629330587921) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G023082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P07AtanP3_exact : (q11EdgeS000G023082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G023082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G023082P07AtanP3 = N3.frac (1978678227997506119569452615173929727074899867353664629330587921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e0fc8a2330f90690
  have hBridge2 : q11EdgeS000G023082P07AtanP2 = N3.frac (1576098842482655272009871352415149887107681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_79ea68cb3cb61b31
  have hBridge3 : q11EdgeS000G023082P07AtanDown = N3.frac (35432015929) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35432015929 : Int) * (35432015929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1255427752792909733041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanDown) = N3.frac (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P07AtanDown ^ 2) = (q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanDown) := pow_two q11EdgeS000G023082P07AtanDown
  have hBridge10 : (q11EdgeS000G023082P07AtanDown ^ 2) = N3.frac (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1576098842482655272009871352415149887107681 : Int) * (1255427752792909733041 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1978678227997506119569452615173929727074899867353664629330587921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P07AtanP2 * (q11EdgeS000G023082P07AtanDown ^ 2)) = N3.frac (1978678227997506119569452615173929727074899867353664629330587921) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1978678227997506119569452615173929727074899867353664629330587921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1978678227997506119569452615173929727074899867353664629330587921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P07AtanP2 * (q11EdgeS000G023082P07AtanDown ^ 2)) = q11EdgeS000G023082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P07AtanDown ^ 2) 2 q11EdgeS000G023082P07AtanP2 q11EdgeS000G023082P07AtanP3 q11EdgeS000G023082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9416c928cd444f99 : q11EdgeS000G023082P07AtanP4 = N3.frac (2484087561275165794832862613819906185223675001774762218197613790874944278975689197761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G023082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P07AtanP4_exact : (q11EdgeS000G023082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G023082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G023082P07AtanP4 = N3.frac (2484087561275165794832862613819906185223675001774762218197613790874944278975689197761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9416c928cd444f99
  have hBridge2 : q11EdgeS000G023082P07AtanP3 = N3.frac (1978678227997506119569452615173929727074899867353664629330587921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e0fc8a2330f90690
  have hBridge3 : q11EdgeS000G023082P07AtanDown = N3.frac (35432015929) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35432015929 : Int) * (35432015929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1255427752792909733041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanDown) = N3.frac (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P07AtanDown ^ 2) = (q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanDown) := pow_two q11EdgeS000G023082P07AtanDown
  have hBridge10 : (q11EdgeS000G023082P07AtanDown ^ 2) = N3.frac (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1978678227997506119569452615173929727074899867353664629330587921 : Int) * (1255427752792909733041 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2484087561275165794832862613819906185223675001774762218197613790874944278975689197761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P07AtanP3 * (q11EdgeS000G023082P07AtanDown ^ 2)) = N3.frac (2484087561275165794832862613819906185223675001774762218197613790874944278975689197761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2484087561275165794832862613819906185223675001774762218197613790874944278975689197761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2484087561275165794832862613819906185223675001774762218197613790874944278975689197761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P07AtanP3 * (q11EdgeS000G023082P07AtanDown ^ 2)) = q11EdgeS000G023082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P07AtanDown ^ 2) 3 q11EdgeS000G023082P07AtanP3 q11EdgeS000G023082P07AtanP4 q11EdgeS000G023082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e978652496232154 : q11EdgeS000G023082P07AtanP5 = N3.frac (3118592464792500852295474366916708627304025215234054586456535684884652352385582422254139613997661964921201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G023082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P07AtanP5_exact : (q11EdgeS000G023082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G023082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G023082P07AtanP5 = N3.frac (3118592464792500852295474366916708627304025215234054586456535684884652352385582422254139613997661964921201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e978652496232154
  have hBridge2 : q11EdgeS000G023082P07AtanP4 = N3.frac (2484087561275165794832862613819906185223675001774762218197613790874944278975689197761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9416c928cd444f99
  have hBridge3 : q11EdgeS000G023082P07AtanDown = N3.frac (35432015929) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35432015929 : Int) * (35432015929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1255427752792909733041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanDown) = N3.frac (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P07AtanDown ^ 2) = (q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanDown) := pow_two q11EdgeS000G023082P07AtanDown
  have hBridge10 : (q11EdgeS000G023082P07AtanDown ^ 2) = N3.frac (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2484087561275165794832862613819906185223675001774762218197613790874944278975689197761 : Int) * (1255427752792909733041 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3118592464792500852295474366916708627304025215234054586456535684884652352385582422254139613997661964921201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P07AtanP4 * (q11EdgeS000G023082P07AtanDown ^ 2)) = N3.frac (3118592464792500852295474366916708627304025215234054586456535684884652352385582422254139613997661964921201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3118592464792500852295474366916708627304025215234054586456535684884652352385582422254139613997661964921201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3118592464792500852295474366916708627304025215234054586456535684884652352385582422254139613997661964921201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P07AtanP4 * (q11EdgeS000G023082P07AtanDown ^ 2)) = q11EdgeS000G023082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P07AtanDown ^ 2) 4 q11EdgeS000G023082P07AtanP4 q11EdgeS000G023082P07AtanP5 q11EdgeS000G023082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fed1dfe9da34360a : q11EdgeS000G023082P07AtanP6 = N3.frac (3915167529951350810177687466484236235539684116470621500276385029061792846108523373189374086222064472668955163973980991511102241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G023082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P07AtanP6_exact : (q11EdgeS000G023082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G023082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G023082P07AtanP6 = N3.frac (3915167529951350810177687466484236235539684116470621500276385029061792846108523373189374086222064472668955163973980991511102241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fed1dfe9da34360a
  have hBridge2 : q11EdgeS000G023082P07AtanP5 = N3.frac (3118592464792500852295474366916708627304025215234054586456535684884652352385582422254139613997661964921201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e978652496232154
  have hBridge3 : q11EdgeS000G023082P07AtanDown = N3.frac (35432015929) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35432015929 : Int) * (35432015929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1255427752792909733041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanDown) = N3.frac (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P07AtanDown ^ 2) = (q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanDown) := pow_two q11EdgeS000G023082P07AtanDown
  have hBridge10 : (q11EdgeS000G023082P07AtanDown ^ 2) = N3.frac (1255427752792909733041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3118592464792500852295474366916708627304025215234054586456535684884652352385582422254139613997661964921201 : Int) * (1255427752792909733041 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3915167529951350810177687466484236235539684116470621500276385029061792846108523373189374086222064472668955163973980991511102241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P07AtanP5 * (q11EdgeS000G023082P07AtanDown ^ 2)) = N3.frac (3915167529951350810177687466484236235539684116470621500276385029061792846108523373189374086222064472668955163973980991511102241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3915167529951350810177687466484236235539684116470621500276385029061792846108523373189374086222064472668955163973980991511102241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3915167529951350810177687466484236235539684116470621500276385029061792846108523373189374086222064472668955163973980991511102241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P07AtanP5 * (q11EdgeS000G023082P07AtanDown ^ 2)) = q11EdgeS000G023082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P07AtanDown ^ 2) 5 q11EdgeS000G023082P07AtanP5 q11EdgeS000G023082P07AtanP6 q11EdgeS000G023082P07AtanP5_exact hBridge19
def q11EdgeS000G023082P07AtanSeries : QI := ⟨((4980696822496059170182393799770976645674436927704693081666046549870349857068558783213192329902131418876906860731144206682262086954339493720136294330665531187551 : Rat) / (45045 * 2 ^ 520)), ((4980696822636678334592723058355123829144360445942810750642924884198858973465060326296452856557355646832498825676999465034844681562695354713668432639662378606241 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G023082P07AtanShifted : QI := ⟨((4980696822496059170182393799770976645674436927704693081666046549870349857068558783213192329902131418876906860731144206682262086954339493720136294330665531187551 : Rat) / (45045 * 2 ^ 520)), ((4980696822636678334592723058355123829144360445942810750642924884198858973465060326296452856557355646832498825676999465034844681562695354713668432639662378606241 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G023082P07AtanPositive : QI := ⟨((4537275342941003073765576028079428800479660205403748082599534369001995145362829530230727444564747145612572432886090251888430794081427479973265152271705990945734928740130374307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4537275342943685171490173792763831370631910930615362139428159716464952472191060112646895514564357908592561364780008161690390086979127389166671019622906379624667757505254374749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G023082P07AtanValue : QI := ⟨((1691689067587 : Rat) / 1099511627776), ((1691689067589 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8e82869b4e894f08 : q11EdgeS000G023082P07AtanSeries.lo = N3.frac (4980696822496059170182393799770976645674436927704693081666046549870349857068558783213192329902131418876906860731144206682262086954339493720136294330665531187551) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f88db5b80e7f291 : q11EdgeS000G023082P07AtanSeries.hi = N3.frac (4980696822636678334592723058355123829144360445942810750642924884198858973465060326296452856557355646832498825676999465034844681562695354713668432639662378606241) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P07AtanSeries_exact : atser q11EdgeS000G023082P07AtanRatio = q11EdgeS000G023082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G023082P07AtanRatio q11EdgeS000G023082P07AtanDown q11EdgeS000G023082P07AtanUp q11EdgeS000G023082P07AtanH0 q11EdgeS000G023082P07AtanP6 q11EdgeS000G023082P07AtanSeries
    q11EdgeS000G023082P07AtanDown_exact q11EdgeS000G023082P07AtanUp_exact q11EdgeS000G023082P07AtanH0_exact q11EdgeS000G023082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P07AtanDown = N3.frac (35432015929) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G023082P07AtanUp = N3.frac (17716007965) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G023082P07AtanH0 = N3.frac (8944400534053483563680985577941081386306092267433924771469886685944626369738151956427605656619280007454501723505027323707893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_11a3758d9cc331ce
  have hBridge7 : q11EdgeS000G023082P07AtanP6 = N3.frac (3915167529951350810177687466484236235539684116470621500276385029061792846108523373189374086222064472668955163973980991511102241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fed1dfe9da34360a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (35432015929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35432015929 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G023082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (35432015929 : Int) * (8944400534053483563680985577941081386306092267433924771469886685944626369738151956427605656619280007454501723505027323707893 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (316918142197939136566284366872027666703082863689462550457708709800215021944515643679165437560664833512639143809988081845198304119027597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanH0) = N3.frac (316918142197939136566284366872027666703082863689462550457708709800215021944515643679165437560664833512639143809988081845198304119027597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (35432015929 : Int) * (3915167529951350810177687466484236235539684116470621500276385029061792846108523373189374086222064472668955163973980991511102241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (138722278285939846501282877632853111925041083526415352258322752252254572048615445821514714156560007826871404513712901432764588383459596889 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanP6) = N3.frac (138722278285939846501282877632853111925041083526415352258322752252254572048615445821514714156560007826871404513712901432764588383459596889) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (138722278285939846501282877632853111925041083526415352258322752252254572048615445821514714156560007826871404513712901432764588383459596889 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (138722278285939846501282877632853111925041083526415352258322752252254572048615445821514714156560007826871404513712901432764588383459596889 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanP6) / (13 : Rat)) = N3.frac (138722278285939846501282877632853111925041083526415352258322752252254572048615445821514714156560007826871404513712901432764588383459596889) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((316918142197939136566284366872027666703082863689462550457708709800215021944515643679165437560664833512639143809988081845198304119027597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (138722278285939846501282877632853111925041083526415352258322752252254572048615445821514714156560007826871404513712901432764588383459596889 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4980696822496059170182393799770976645674436927704693081666046549870349857068558783213192329902131418876906860731144206682262086954339493720136294330665531187551 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanH0) - ((q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanP6) / (13 : Rat))) = N3.frac (4980696822496059170182393799770976645674436927704693081666046549870349857068558783213192329902131418876906860731144206682262086954339493720136294330665531187551) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((316918142197939136566284366872027666703082863689462550457708709800215021944515643679165437560664833512639143809988081845198304119027597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (138722278285939846501282877632853111925041083526415352258322752252254572048615445821514714156560007826871404513712901432764588383459596889 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4980696822496059171143739188292539781928327269700365147306581258708408248218735456321316514199036458420003829836105060922480920234369900649194891828040537628321 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanH0) + ((q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanP6) / (13 : Rat))) = N3.frac (4980696822496059171143739188292539781928327269700365147306581258708408248218735456321316514199036458420003829836105060922480920234369900649194891828040537628321) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((17716007965 : Int) * 1099511627776 - (35432015929 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G023082P07AtanUp - q11EdgeS000G023082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4980696822496059171143739188292539781928327269700365147306581258708408248218735456321316514199036458420003829836105060922480920234369900649194891828040537628321 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4980696822636678334592723058355123829144360445942810750642924884198858973465060326296452856557355646832498825676999465034844681562695354713668432639662378606241 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanH0) + ((q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G023082P07AtanUp - q11EdgeS000G023082P07AtanDown)) = N3.frac (4980696822636678334592723058355123829144360445942810750642924884198858973465060326296452856557355646832498825676999465034844681562695354713668432639662378606241) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G023082P07AtanSeries.lo = N3.frac (4980696822496059170182393799770976645674436927704693081666046549870349857068558783213192329902131418876906860731144206682262086954339493720136294330665531187551) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e82869b4e894f08
  have hBridge52 : q11EdgeS000G023082P07AtanSeries.hi = N3.frac (4980696822636678334592723058355123829144360445942810750642924884198858973465060326296452856557355646832498825676999465034844681562695354713668432639662378606241) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f88db5b80e7f291
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4980696822496059170182393799770976645674436927704693081666046549870349857068558783213192329902131418876906860731144206682262086954339493720136294330665531187551 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4980696822496059170182393799770976645674436927704693081666046549870349857068558783213192329902131418876906860731144206682262086954339493720136294330665531187551 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanH0) - ((q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanP6) / (13 : Rat))) = q11EdgeS000G023082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4980696822636678334592723058355123829144360445942810750642924884198858973465060326296452856557355646832498825676999465034844681562695354713668432639662378606241 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4980696822636678334592723058355123829144360445942810750642924884198858973465060326296452856557355646832498825676999465034844681562695354713668432639662378606241 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanH0) + ((q11EdgeS000G023082P07AtanDown * q11EdgeS000G023082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G023082P07AtanUp - q11EdgeS000G023082P07AtanDown)) = q11EdgeS000G023082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_510ec5b82dbbc87d : q11EdgeS000G023082P07AtanShifted.lo = N3.frac (4980696822496059170182393799770976645674436927704693081666046549870349857068558783213192329902131418876906860731144206682262086954339493720136294330665531187551) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_11e5d84acfe4d26b : q11EdgeS000G023082P07AtanShifted.hi = N3.frac (4980696822636678334592723058355123829144360445942810750642924884198858973465060326296452856557355646832498825676999465034844681562695354713668432639662378606241) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P07AtanShifted_exact : atanS q11EdgeS000G023082P07AtanReduced = q11EdgeS000G023082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G023082P07AtanReduced q11EdgeS000G023082P07AtanRatio q11EdgeS000G023082P07AtanIndex q11EdgeS000G023082P07AtanSeries q11EdgeS000G023082P07AtanShifted
    q11EdgeS000G023082P07AtanIndex_exact q11EdgeS000G023082P07AtanRatio_exact q11EdgeS000G023082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P07AtanSeries.lo = N3.frac (4980696822496059170182393799770976645674436927704693081666046549870349857068558783213192329902131418876906860731144206682262086954339493720136294330665531187551) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e82869b4e894f08
  have hBridge5 : q11EdgeS000G023082P07AtanSeries.hi = N3.frac (4980696822636678334592723058355123829144360445942810750642924884198858973465060326296452856557355646832498825676999465034844681562695354713668432639662378606241) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f88db5b80e7f291
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4980696822496059170182393799770976645674436927704693081666046549870349857068558783213192329902131418876906860731144206682262086954339493720136294330665531187551 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4980696822496059170182393799770976645674436927704693081666046549870349857068558783213192329902131418876906860731144206682262086954339493720136294330665531187551 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G023082P07AtanSeries.lo) = N3.frac (4980696822496059170182393799770976645674436927704693081666046549870349857068558783213192329902131418876906860731144206682262086954339493720136294330665531187551) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4980696822636678334592723058355123829144360445942810750642924884198858973465060326296452856557355646832498825676999465034844681562695354713668432639662378606241 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4980696822636678334592723058355123829144360445942810750642924884198858973465060326296452856557355646832498825676999465034844681562695354713668432639662378606241 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G023082P07AtanSeries.hi) = N3.frac (4980696822636678334592723058355123829144360445942810750642924884198858973465060326296452856557355646832498825676999465034844681562695354713668432639662378606241) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G023082P07AtanShifted.lo = N3.frac (4980696822496059170182393799770976645674436927704693081666046549870349857068558783213192329902131418876906860731144206682262086954339493720136294330665531187551) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_510ec5b82dbbc87d
  have hBridge17 : q11EdgeS000G023082P07AtanShifted.hi = N3.frac (4980696822636678334592723058355123829144360445942810750642924884198858973465060326296452856557355646832498825676999465034844681562695354713668432639662378606241) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11e5d84acfe4d26b
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (4980696822496059170182393799770976645674436927704693081666046549870349857068558783213192329902131418876906860731144206682262086954339493720136294330665531187551 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4980696822496059170182393799770976645674436927704693081666046549870349857068558783213192329902131418876906860731144206682262086954339493720136294330665531187551 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G023082P07AtanSeries.lo) = q11EdgeS000G023082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (4980696822636678334592723058355123829144360445942810750642924884198858973465060326296452856557355646832498825676999465034844681562695354713668432639662378606241 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4980696822636678334592723058355123829144360445942810750642924884198858973465060326296452856557355646832498825676999465034844681562695354713668432639662378606241 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G023082P07AtanSeries.hi) = q11EdgeS000G023082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G023082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2d0bdd7a16abf49e : q11EdgeS000G023082P07AtanPositive.lo = N3.frac (4537275342941003073765576028079428800479660205403748082599534369001995145362829530230727444564747145612572432886090251888430794081427479973265152271705990945734928740130374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9d9dbf5a2d38b85b : q11EdgeS000G023082P07AtanPositive.hi = N3.frac (4537275342943685171490173792763831370631910930615362139428159716464952472191060112646895514564357908592561364780008161690390086979127389166671019622906379624667757505254374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P07AtanPositive_exact : atanP q11EdgeS000G023082P07AtanMagnitude = q11EdgeS000G023082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G023082P07AtanMagnitude q11EdgeS000G023082P07AtanReduced q11EdgeS000G023082P07AtanShifted q11EdgeS000G023082P07AtanPositive
    q11EdgeS000G023082P07AtanReduced_exact q11EdgeS000G023082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P07AtanMagnitude = N3.frac (200154004743857237107) (6450008990625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6450008990625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6450008990624999999 rfl
  have hInt7 : (1 : Int) * 6450008990625000000 < (200154004743857237107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193703995753232237106 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G023082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G023082P07AtanShifted.lo = N3.frac (4980696822496059170182393799770976645674436927704693081666046549870349857068558783213192329902131418876906860731144206682262086954339493720136294330665531187551) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_510ec5b82dbbc87d
  have hBridge24 : q11EdgeS000G023082P07AtanShifted.hi = N3.frac (4980696822636678334592723058355123829144360445942810750642924884198858973465060326296452856557355646832498825676999465034844681562695354713668432639662378606241) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11e5d84acfe4d26b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4980696822636678334592723058355123829144360445942810750642924884198858973465060326296452856557355646832498825676999465034844681562695354713668432639662378606241 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4537275342941003073765576028079428800479660205403748082599534369001995145362829530230727444564747145612572432886090251888430794081427479973265152271705990945734928740130374307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G023082P07AtanShifted.hi) = N3.frac (4537275342941003073765576028079428800479660205403748082599534369001995145362829530230727444564747145612572432886090251888430794081427479973265152271705990945734928740130374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4980696822496059170182393799770976645674436927704693081666046549870349857068558783213192329902131418876906860731144206682262086954339493720136294330665531187551 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4537275342943685171490173792763831370631910930615362139428159716464952472191060112646895514564357908592561364780008161690390086979127389166671019622906379624667757505254374749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G023082P07AtanShifted.lo) = N3.frac (4537275342943685171490173792763831370631910930615362139428159716464952472191060112646895514564357908592561364780008161690390086979127389166671019622906379624667757505254374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G023082P07AtanPositive.lo = N3.frac (4537275342941003073765576028079428800479660205403748082599534369001995145362829530230727444564747145612572432886090251888430794081427479973265152271705990945734928740130374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d0bdd7a16abf49e
  have hBridge46 : q11EdgeS000G023082P07AtanPositive.hi = N3.frac (4537275342943685171490173792763831370631910930615362139428159716464952472191060112646895514564357908592561364780008161690390086979127389166671019622906379624667757505254374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d9dbf5a2d38b85b
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4537275342941003073765576028079428800479660205403748082599534369001995145362829530230727444564747145612572432886090251888430794081427479973265152271705990945734928740130374307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4537275342941003073765576028079428800479660205403748082599534369001995145362829530230727444564747145612572432886090251888430794081427479973265152271705990945734928740130374307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G023082P07AtanShifted.hi) = q11EdgeS000G023082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4537275342943685171490173792763831370631910930615362139428159716464952472191060112646895514564357908592561364780008161690390086979127389166671019622906379624667757505254374749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4537275342943685171490173792763831370631910930615362139428159716464952472191060112646895514564357908592561364780008161690390086979127389166671019622906379624667757505254374749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G023082P07AtanShifted.lo) = q11EdgeS000G023082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G023082P07AtanValue_exact : atanI q11EdgeS000G023082P07AtanArgument = q11EdgeS000G023082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G023082P07AtanArgument q11EdgeS000G023082P07AtanMagnitude q11EdgeS000G023082P07AtanPositive q11EdgeS000G023082P07AtanValue
    q11EdgeS000G023082P07AtanMagnitude_exact q11EdgeS000G023082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P07AtanArgument = N3.frac (200154004743857237107) (6450008990625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6450008990625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6450008990624999999 rfl
  have hInt7 : (0 : Int) * 6450008990625000000 ≤ (200154004743857237107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200154004743857237107 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G023082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G023082P07AtanPositive.lo = N3.frac (4537275342941003073765576028079428800479660205403748082599534369001995145362829530230727444564747145612572432886090251888430794081427479973265152271705990945734928740130374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d0bdd7a16abf49e
  have hBridge10 : q11EdgeS000G023082P07AtanPositive.hi = N3.frac (4537275342943685171490173792763831370631910930615362139428159716464952472191060112646895514564357908592561364780008161690390086979127389166671019622906379624667757505254374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d9dbf5a2d38b85b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1691689067587 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4537275342941003073765576028079428800479660205403748082599534369001995145362829530230727444564747145612572432886090251888430794081427479973265152271705990945734928740130374307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2302416310817255121408431125108695057201329701603341735476600828776803146780640228817887947786080953620104596686151789129528495358725602482763929573548242880112748749737951232 rfl
  have hInt13 : (4537275342941003073765576028079428800479660205403748082599534369001995145362829530230727444564747145612572432886090251888430794081427479973265152271705990945734928740130374307 : Int) * 1099511627776 < ((1691689067587 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 646581287836379089286451472763289019030643117676855333368896364741003790400331077676450078390326101557129217044367078842675331063462548118979740931720595519887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G023082P07AtanPositive.lo) = N3.frac (1691689067587) 1099511627776 := root129_rdn_cert (1691689067587 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1691689067589 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4537275342943685171490173792763831370631910930615362139428159716464952472191060112646895514564357908592561364780008161690390086979127389166671019622906379624667757505254374749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2302416347190414913712025353415938008467610566247968728080905918992439031865146627991891612146624919588154343427440849197307672545609868628493083005596198585878453218101428223 rfl
  have hInt17 : (4537275342943685171490173792763831370631910930615362139428159716464952472191060112646895514564357908592561364780008161690390086979127389166671019622906379624667757505254374749 : Int) * 1099511627776 ≤ (1691689067589 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 646581251463219296982857244456046067764362253032228340764591274525367905315824678502446414029782135589079470303078018774896153876578281973250587499672639814121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G023082P07AtanPositive.hi) = N3.frac (1691689067589) 1099511627776 := root129_rup_cert (1691689067589 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G023082P07AtanValue.lo = N3.frac (1691689067587) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G023082P07AtanValue.hi = N3.frac (1691689067589) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1691689067587 : Int) * 1099511627776 = (1691689067587 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G023082P07AtanPositive.lo) = q11EdgeS000G023082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1691689067589 : Int) * 1099511627776 = (1691689067589 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G023082P07AtanPositive.hi) = q11EdgeS000G023082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G023082P07 : EV := ⟨⟨((-989254451205 : Rat) / 1099511627776), ((-494627225601 : Rat) / 549755813888)⟩, ⟨((272485233991 : Rat) / 1099511627776), ((544970467985 : Rat) / 2199023255552)⟩, ⟨((1691689067587 : Rat) / 1099511627776), ((1691689067589 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G023082P07AtU_exact : edge q11EdgeS000G023082P07U q11EdgeS000G023082Y = q11EdgeS000G023082P07 := by
  refine q11Edge082_exact q11EdgeS000G023082P07U q11EdgeS000G023082Y q11EdgeS000G023082P07LogArgument q11EdgeS000G023082P07AtanArgument q11EdgeS000G023082P07LogValue q11EdgeS000G023082P07AtanValue q11EdgeS000G023082P07
    q11EdgeS000G023082P07LogArgument_exact q11EdgeS000G023082P07AtanArgument_exact q11EdgeS000G023082P07LogValue_exact q11EdgeS000G023082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P07U = N3.frac (200154004743857237107) (156300772628719230625) := rfl
  have hBridge5 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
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
  have hInt17 : 0 < (156300772628719230625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156300772628719230624 rfl
  have hInt18 : (0 : Int) * 156300772628719230625 ≤ (200154004743857237107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200154004743857237107 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G023082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250081236205950769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250081236205950768 rfl
  have hInt22 : (0 : Int) * 250081236205950769 ≤ (10320014385000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10320014385000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G023082P07LogValue.lo = N3.frac (272485233991) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G023082P07LogValue.hi = N3.frac (544970467985) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (272485233991 : Int) * (1099511627776 : Int) = (272485233991 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P07LogValue.lo) = N3.frac (272485233991) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (544970467985 : Int) * (2199023255552 : Int) = (544970467985 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P07LogValue.hi) = N3.frac (544970467985) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G023082P07AtanValue.lo = N3.frac (1691689067587) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G023082P07AtanValue.hi = N3.frac (1691689067589) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((272485233991 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-827026393785 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P07LogValue.lo) - (1 : Rat)) = N3.frac (-827026393785) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156300772628719230625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (34370903387129909550113619968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (200154004743857237107 : Int) * (-827026393785 : Int) * (34370903387129909550113619968000 : Int) = (-33106528948987606687095179235999 : Int) * 156300772628719230625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P07LogValue.lo) - (1 : Rat))) = N3.frac (-33106528948987606687095179235999) (34370903387129909550113619968000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4296362923391238693764202496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10320014385000000 : Int) * (1691689067587 : Int) * (4296362923391238693764202496 : Int) = (272785242381954331859296875 : Int) * 250081236205950769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G023082Y * q11EdgeS000G023082P07AtanValue.lo) = N3.frac (272785242381954331859296875) (4296362923391238693764202496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (34370903387129909550113619968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4296362923391238693764202496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (34370903387129909550113619968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-33106528948987606687095179235999 : Int) * 4296362923391238693764202496 + (272785242381954331859296875 : Int) * 34370903387129909550113619968000) * (34370903387129909550113619968000 : Int) = (-30924247009931972032220804235999 : Int) * 34370903387129909550113619968000 * 4296362923391238693764202496 := rfl
  have hBridge57 : ((q11EdgeS000G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P07AtanValue.lo)) = N3.frac (-30924247009931972032220804235999) (34370903387129909550113619968000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((544970467985 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654052787567 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1654052787567) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156300772628719230625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343709033871299095501136199680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (200154004743857237107 : Int) * (-1654052787567 : Int) * (343709033871299095501136199680000 : Int) = (-331065289489275604856720220648669 : Int) * 156300772628719230625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P07LogValue.hi) - (1 : Rat))) = N3.frac (-331065289489275604856720220648669) (343709033871299095501136199680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4296362923391238693764202496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10320014385000000 : Int) * (1691689067589 : Int) * (4296362923391238693764202496 : Int) = (272785242382276832308828125 : Int) * 250081236205950769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G023082Y * q11EdgeS000G023082P07AtanValue.hi) = N3.frac (272785242382276832308828125) (4296362923391238693764202496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343709033871299095501136199680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4296362923391238693764202496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343709033871299095501136199680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-331065289489275604856720220648669 : Int) * 4296362923391238693764202496 + (272785242382276832308828125 : Int) * 343709033871299095501136199680000) * (343709033871299095501136199680000 : Int) = (-309242470098693458272013970648669 : Int) * 343709033871299095501136199680000 * 4296362923391238693764202496 := rfl
  have hBridge77 : ((q11EdgeS000G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P07AtanValue.hi)) = N3.frac (-309242470098693458272013970648669) (343709033871299095501136199680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (34370903387129909550113619968000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-989254451205 : Int) * 34370903387129909550113619968000 ≤ (-30924247009931972032220804235999 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17870923866134381064673113931776 rfl
  have hInt80 : (-30924247009931972032220804235999 : Int) * 1099511627776 < ((-989254451205 : Int)+1) * 34370903387129909550113619968000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16499979520995528485440506036223 rfl
  have hBridge81 : (rdn ((q11EdgeS000G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P07AtanValue.lo))) = N3.frac (-989254451205) 1099511627776 := root129_rdn_cert (-989254451205 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343709033871299095501136199680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-989254451202 : Int)-1) * 343709033871299095501136199680000 < (-309242470098693458272013970648669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179873577141964423664285417209855 rfl
  have hInt84 : (-309242470098693458272013970648669 : Int) * 1099511627776 ≤ (-989254451202 : Int) * 343709033871299095501136199680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 163835456729334671836850782470144 rfl
  have hBridge85 : (rup ((q11EdgeS000G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P07AtanValue.hi))) = N3.frac (-989254451202) 1099511627776 := root129_rup_cert (-989254451202 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G023082P07.g.lo = N3.frac (-989254451205) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-989254451205 : Int) * 1099511627776 = (-989254451205 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P07AtanValue.lo))) = q11EdgeS000G023082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G023082P07.g.hi = N3.frac (-494627225601) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-989254451202 : Int) * 549755813888 = (-494627225601 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P07AtanValue.hi))) = q11EdgeS000G023082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G023082P07.l.lo = N3.frac (272485233991) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (272485233991 : Int) * 1099511627776 = (272485233991 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P07LogValue.lo) = q11EdgeS000G023082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G023082P07.l.hi = N3.frac (544970467985) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (544970467985 : Int) * 2199023255552 = (544970467985 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P07LogValue.hi) = q11EdgeS000G023082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G023082P07.a.lo = N3.frac (1691689067587) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1691689067587 : Int) * 1099511627776 = (1691689067587 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G023082P07AtanValue.lo = q11EdgeS000G023082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G023082P07.a.hi = N3.frac (1691689067589) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1691689067589 : Int) * 1099511627776 = (1691689067589 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G023082P07AtanValue.hi = q11EdgeS000G023082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G023082P07_exact : edge (q11EdgeS000G023082X - pinnedEdge 7) q11EdgeS000G023082Y = q11EdgeS000G023082P07 := by
  rw [q11EdgeS000G023082P07U_exact]
  exact q11EdgeS000G023082P07AtU_exact

end Li2Lean.P0.Q11Data
end
