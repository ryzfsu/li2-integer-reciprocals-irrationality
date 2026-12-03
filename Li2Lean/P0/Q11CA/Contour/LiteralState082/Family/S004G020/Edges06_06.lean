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
def q11EdgeS004G020082P06U : Rat := ((6160538996753018978289 : Rat) / 5757660409708729805000)
def q11EdgeS004G020082P06LogArgument : Rat := ((57818475503282443429524461297351409453367521 : Rat) / 33150653393527298359355878426495338025000000)
def q11EdgeS004G020082P06AtanArgument : Rat := ((2053512998917672992763 : Rat) / 1485718485850000000000)
theorem q11EdgeS004G020082P06U_exact : q11EdgeS004G020082X - pinnedEdge 6 = q11EdgeS004G020082P06U := by
  have hBridge1 : q11EdgeS004G020082X = N3.frac (11918199406461748783289) (5757660409708729805000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11918199406461748783289 : Int) * 32 - (32 : Int) * 5757660409708729805000) * (5757660409708729805000 : Int) = (6160538996753018978289 : Int) * 5757660409708729805000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G020082X - pinnedEdge 6) = N3.frac (6160538996753018978289) (5757660409708729805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G020082P06U = N3.frac (6160538996753018978289) (5757660409708729805000) := rfl
  have hInt9 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6160538996753018978289 : Int) * 5757660409708729805000 = (6160538996753018978289 : Int) * 5757660409708729805000 := rfl
  have hBridge12 : (q11EdgeS004G020082X - pinnedEdge 6) = q11EdgeS004G020082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G020082P06LogArgument_exact : q11EdgeS004G020082P06U ^ 2 + q11EdgeS004G020082Y ^ 2 = q11EdgeS004G020082P06LogArgument := by
  have hBridge1 : q11EdgeS004G020082P06U = N3.frac (6160538996753018978289) (5757660409708729805000) := rfl
  have hInt2 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6160538996753018978289 : Int) * (6160538996753018978289 : Int) * (33150653393527298359355878426495338025000000 : Int) = (37952240730514693577521961297351409453367521 : Int) * 5757660409708729805000 * 5757660409708729805000 := rfl
  have hBridge6 : (q11EdgeS004G020082P06U * q11EdgeS004G020082P06U) = N3.frac (37952240730514693577521961297351409453367521) (33150653393527298359355878426495338025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P06U ^ 2) = (q11EdgeS004G020082P06U * q11EdgeS004G020082P06U) := pow_two q11EdgeS004G020082P06U
  have hBridge8 : (q11EdgeS004G020082P06U ^ 2) = N3.frac (37952240730514693577521961297351409453367521) (33150653393527298359355878426495338025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((37952240730514693577521961297351409453367521 : Int) * 1326026135741091934374235137059813521 + (794649390910709994080100000000000000 : Int) * 33150653393527298359355878426495338025000000) * (33150653393527298359355878426495338025000000 : Int) = (57818475503282443429524461297351409453367521 : Int) * 33150653393527298359355878426495338025000000 * 1326026135741091934374235137059813521 := rfl
  have hBridge21 : ((q11EdgeS004G020082P06U ^ 2) + (q11EdgeS004G020082Y ^ 2)) = N3.frac (57818475503282443429524461297351409453367521) (33150653393527298359355878426495338025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G020082P06LogArgument = N3.frac (57818475503282443429524461297351409453367521) (33150653393527298359355878426495338025000000) := rfl
  have hInt23 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57818475503282443429524461297351409453367521 : Int) * 33150653393527298359355878426495338025000000 = (57818475503282443429524461297351409453367521 : Int) * 33150653393527298359355878426495338025000000 := rfl
  have hBridge26 : ((q11EdgeS004G020082P06U ^ 2) + (q11EdgeS004G020082Y ^ 2)) = q11EdgeS004G020082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G020082P06AtanArgument_exact : q11EdgeS004G020082P06U / q11EdgeS004G020082Y = q11EdgeS004G020082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G020082P06U = N3.frac (6160538996753018978289) (5757660409708729805000) := rfl
  have hBridge2 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1485718485850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (891431091510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6160538996753018978289 : Int) * 1151532081941745961 * (1485718485850000000000 : Int) = (2053512998917672992763 : Int) * 5757660409708729805000 * (891431091510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G020082P06U / q11EdgeS004G020082Y) = N3.frac (2053512998917672992763) (1485718485850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G020082P06AtanArgument = N3.frac (2053512998917672992763) (1485718485850000000000) := rfl
  have hInt10 : (1485718485850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1485718485850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2053512998917672992763 : Int) * 1485718485850000000000 = (2053512998917672992763 : Int) * 1485718485850000000000 := rfl
  have hBridge13 : (q11EdgeS004G020082P06U / q11EdgeS004G020082Y) = q11EdgeS004G020082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G020082P06LogK : Int := 1
def q11EdgeS004G020082P06LogDown : Rat := ((958836095347 : Rat) / 1099511627776)
def q11EdgeS004G020082P06LogUp : Rat := ((239709023837 : Rat) / 274877906944)
def q11EdgeS004G020082P06LogY : Rat := ((-140675532429 : Rat) / 2058347723123)
theorem q11EdgeS004G020082P06LogK_exact : logRed q11EdgeS004G020082P06LogArgument = q11EdgeS004G020082P06LogK := by
  have hBridge1 : q11EdgeS004G020082P06LogArgument = N3.frac (57818475503282443429524461297351409453367521) (33150653393527298359355878426495338025000000) := rfl
  have hInt2 : (33150653393527298359355878426495338025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11532976131118818321301700952107438862534881 : Int) * 57818475503282443429524461297351409453367521 + (-20114810106494965520080574127052156993098791 : Int) * 33150653393527298359355878426495338025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G020082P06LogArgument.num = (57818475503282443429524461297351409453367521 : Int) ∧ q11EdgeS004G020082P06LogArgument.den = (33150653393527298359355878426495338025000000 : Nat) := N3.canonical hInt2 (11532976131118818321301700952107438862534881) (-20114810106494965520080574127052156993098791) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 57818475503282443429524461297351409453367521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (57818475503282443429524461297351409453367521 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 57818475503282443429524461297351409453367521 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 33150653393527298359355878426495338025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (33150653393527298359355878426495338025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 33150653393527298359355878426495338025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (66301306787054596718711756852990676050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57818475503282443429524461297351409453367521 : Int) * 1 * (66301306787054596718711756852990676050000000 : Int) = (57818475503282443429524461297351409453367521 : Int) * 33150653393527298359355878426495338025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G020082P06LogArgument / pow2z (1 : Int)) = N3.frac (57818475503282443429524461297351409453367521) (66301306787054596718711756852990676050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (66301306787054596718711756852990676050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66301306787054596718711756852990676049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (57818475503282443429524461297351409453367521 : Int) * 3 ≤ (4 : Int) * 66301306787054596718711756852990676050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91749800638371056586273643519908475839897437 rfl
  have hBridge42 : (q11EdgeS004G020082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (66301306787054596718711756852990676050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66301306787054596718711756852990676049999999 rfl
  have hInt45 : (2 : Int) * 66301306787054596718711756852990676050000000 ≤ (57818475503282443429524461297351409453367521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40852812935738136851149870186072876260102563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G020082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G020082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G020082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 57818475503282443429524461297351409453367521 : Int) - (Nat.log2 33150653393527298359355878426495338025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G020082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G020082P06LogDown_exact : rdn (q11EdgeS004G020082P06LogArgument / pow2z q11EdgeS004G020082P06LogK) = q11EdgeS004G020082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G020082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G020082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G020082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P06LogArgument = N3.frac (57818475503282443429524461297351409453367521) (33150653393527298359355878426495338025000000) := rfl
  have hInt10 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (66301306787054596718711756852990676050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57818475503282443429524461297351409453367521 : Int) * 1 * (66301306787054596718711756852990676050000000 : Int) = (57818475503282443429524461297351409453367521 : Int) * 33150653393527298359355878426495338025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P06LogArgument / pow2z q11EdgeS004G020082P06LogK) = N3.frac (57818475503282443429524461297351409453367521) (66301306787054596718711756852990676050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (66301306787054596718711756852990676050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (958836095347 : Int) * 66301306787054596718711756852990676050000000 ≤ (57818475503282443429524461297351409453367521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37880681601736945756312442380208040129863296 rfl
  have hInt18 : (57818475503282443429524461297351409453367521 : Int) * 1099511627776 < ((958836095347 : Int)+1) * 66301306787054596718711756852990676050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28420625185317650962399314472782635920136703 rfl
  have hBridge19 : (rdn (q11EdgeS004G020082P06LogArgument / pow2z q11EdgeS004G020082P06LogK)) = N3.frac (958836095347) 1099511627776 := root129_rdn_cert (958836095347 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G020082P06LogDown = N3.frac (958836095347) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (958836095347 : Int) * 1099511627776 = (958836095347 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G020082P06LogArgument / pow2z q11EdgeS004G020082P06LogK)) = q11EdgeS004G020082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G020082P06LogUp_exact : rup (q11EdgeS004G020082P06LogArgument / pow2z q11EdgeS004G020082P06LogK) = q11EdgeS004G020082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G020082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G020082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G020082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P06LogArgument = N3.frac (57818475503282443429524461297351409453367521) (33150653393527298359355878426495338025000000) := rfl
  have hInt10 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (66301306787054596718711756852990676050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57818475503282443429524461297351409453367521 : Int) * 1 * (66301306787054596718711756852990676050000000 : Int) = (57818475503282443429524461297351409453367521 : Int) * 33150653393527298359355878426495338025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P06LogArgument / pow2z q11EdgeS004G020082P06LogK) = N3.frac (57818475503282443429524461297351409453367521) (66301306787054596718711756852990676050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (66301306787054596718711756852990676050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((958836095348 : Int)-1) * 66301306787054596718711756852990676050000000 < (57818475503282443429524461297351409453367521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37880681601736945756312442380208040129863295 rfl
  have hInt18 : (57818475503282443429524461297351409453367521 : Int) * 1099511627776 ≤ (958836095348 : Int) * 66301306787054596718711756852990676050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28420625185317650962399314472782635920136704 rfl
  have hBridge19 : (rup (q11EdgeS004G020082P06LogArgument / pow2z q11EdgeS004G020082P06LogK)) = N3.frac (958836095348) 1099511627776 := root129_rup_cert (958836095348 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G020082P06LogUp = N3.frac (239709023837) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (958836095348 : Int) * 274877906944 = (239709023837 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G020082P06LogArgument / pow2z q11EdgeS004G020082P06LogK)) = q11EdgeS004G020082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G020082P06LogY_exact : logCoordinate q11EdgeS004G020082P06LogDown = q11EdgeS004G020082P06LogY := by
  have hBridge1 : q11EdgeS004G020082P06LogDown = N3.frac (958836095347) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((958836095347 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-140675532429 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G020082P06LogDown - (1 : Rat)) = N3.frac (-140675532429) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((958836095347 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2058347723123 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G020082P06LogDown + (1 : Rat)) = N3.frac (2058347723123) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-140675532429 : Int) * 1099511627776 * (2058347723123 : Int) = (-140675532429 : Int) * 1099511627776 * (2058347723123 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G020082P06LogDown - (1 : Rat)) / (q11EdgeS004G020082P06LogDown + (1 : Rat))) = N3.frac (-140675532429) (2058347723123) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G020082P06LogDown = ((q11EdgeS004G020082P06LogDown - (1 : Rat)) / (q11EdgeS004G020082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G020082P06LogDown = N3.frac (-140675532429) (2058347723123) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G020082P06LogY = N3.frac (-140675532429) (2058347723123) := rfl
  have hInt23 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-140675532429 : Int) * 2058347723123 = (-140675532429 : Int) * 2058347723123 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G020082P06LogDown = q11EdgeS004G020082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G020082P06LogH0 : Rat := ((526411921626800518878584038587650743632467033963217825119576774106010996128228280903482572226126938382430238391133062438238828 : Rat) / 525591294170094763497149778052375327578460673620639462930342786636496813046443668821234038272088434511322100086399077717409865)
def q11EdgeS004G020082P06LogH1 : Rat := ((124402802246318621744423239562669067486878666278237023504903790220751695218018489784306443597257217729 : Rat) / 372161917798588624855232945872319405699161201066232638532611596158596180484650902550896872681732067555)
def q11EdgeS004G020082P06LogH2 : Rat := ((5875637560090258416522280745133768047124578038484607450398765789984063973728 : Rat) / 29280142742897920494524105203274125521549720186919343886932941582640691390265)
def q11EdgeS004G020082P06LogH3 : Rat := ((198174860896542892173551864361149858582759714749735 : Rat) / 1382183482043087845598227370404313755022989365299357)
def q11EdgeS004G020082P06LogH4 : Rat := ((46782855290959664633364788 : Rat) / 419442739579278188618439771)
def q11EdgeS004G020082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G020082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G020082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G020082P06LogP1 : Rat := ((19789605424182630640041 : Rat) / 4236795349285638268873129)
def q11EdgeS004G020082P06LogP2 : Rat := ((391628482844838596385521284315449785312481681 : Rat) / 17950434831728413579197758057198879935363498250641)
def q11EdgeS004G020082P06LogP3 : Rat := ((7750173148370632197915697464507699019759481938054652314587117588921 : Rat) / 76052318812721871414348325203309416939090182303686607498527120993871925689)
def q11EdgeS004G020082P06LogP4 : Rat := ((153372868575350038788697028652957754425295688889707241945412876824887591273421970960585761 : Rat) / 322218110648128679528340212876467017921351689234833453274988394942507515571126322554889067256910881)
def q11EdgeS004G020082P06LogP5 : Rat := ((3035188551881196865464249461542850105317016158413992824757628225386842970133338820234522326891571157115701056201 : Rat) / 1365172192649596788304285137798377474229767983430232371247643601653238475445308230704503995511918011717719740484153448616649)
def q11EdgeS004G020082P06LogP6 : Rat := ((60065183829725157320278288340370324700365854538126566560540127571526829333486518056598677108154280285022946083789973889608408341944241 : Rat) / 5783955196791889081235097457499538240477250402576282663016885101659214761087129400705310350108476577358859400691126972535712958963776032761138124721)
theorem q11EdgeS004G020082P06LogH6_exact : hsum (q11EdgeS004G020082P06LogY ^ 2) 6 0 = q11EdgeS004G020082P06LogH6 := by
  have hBridge1 : q11EdgeS004G020082P06LogY = N3.frac (-140675532429) (2058347723123) := rfl
  have hInt2 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140675532429 : Int) * (-140675532429 : Int) * (4236795349285638268873129 : Int) = (19789605424182630640041 : Int) * 2058347723123 * 2058347723123 := rfl
  have hBridge6 : (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogY) = N3.frac (19789605424182630640041) (4236795349285638268873129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P06LogY ^ 2) = (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogY) := pow_two q11EdgeS004G020082P06LogY
  have hBridge8 : (q11EdgeS004G020082P06LogY ^ 2) = N3.frac (19789605424182630640041) (4236795349285638268873129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G020082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G020082P06LogH5_exact : hsum (q11EdgeS004G020082P06LogY ^ 2) 5 1 = q11EdgeS004G020082P06LogH5 := by
  have hBridge1 : q11EdgeS004G020082P06LogY = N3.frac (-140675532429) (2058347723123) := rfl
  have hInt2 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140675532429 : Int) * (-140675532429 : Int) * (4236795349285638268873129 : Int) = (19789605424182630640041 : Int) * 2058347723123 * 2058347723123 := rfl
  have hBridge6 : (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogY) = N3.frac (19789605424182630640041) (4236795349285638268873129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P06LogY ^ 2) = (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogY) := pow_two q11EdgeS004G020082P06LogY
  have hBridge8 : (q11EdgeS004G020082P06LogY ^ 2) = N3.frac (19789605424182630640041) (4236795349285638268873129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19789605424182630640041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4236795349285638268873129 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G020082P06LogY ^ 2) * q11EdgeS004G020082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G020082P06LogY ^ 2) * q11EdgeS004G020082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G020082P06LogY ^ 2) * q11EdgeS004G020082P06LogH6)) = q11EdgeS004G020082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P06LogY ^ 2) 5 0 q11EdgeS004G020082P06LogH6 q11EdgeS004G020082P06LogH5 q11EdgeS004G020082P06LogH6_exact hBridge32
theorem q11EdgeS004G020082P06LogH4_exact : hsum (q11EdgeS004G020082P06LogY ^ 2) 4 2 = q11EdgeS004G020082P06LogH4 := by
  have hBridge1 : q11EdgeS004G020082P06LogY = N3.frac (-140675532429) (2058347723123) := rfl
  have hInt2 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140675532429 : Int) * (-140675532429 : Int) * (4236795349285638268873129 : Int) = (19789605424182630640041 : Int) * 2058347723123 * 2058347723123 := rfl
  have hBridge6 : (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogY) = N3.frac (19789605424182630640041) (4236795349285638268873129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P06LogY ^ 2) = (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogY) := pow_two q11EdgeS004G020082P06LogY
  have hBridge8 : (q11EdgeS004G020082P06LogY ^ 2) = N3.frac (19789605424182630640041) (4236795349285638268873129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P06LogH4 = N3.frac (46782855290959664633364788) (419442739579278188618439771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46604748842142020957604419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19789605424182630640041 : Int) * (1 : Int) * (46604748842142020957604419 : Int) = (19789605424182630640041 : Int) * 4236795349285638268873129 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G020082P06LogY ^ 2) * q11EdgeS004G020082P06LogH5) = N3.frac (19789605424182630640041) (46604748842142020957604419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46604748842142020957604419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (419442739579278188618439771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46604748842142020957604419 + (19789605424182630640041 : Int) * 9) * (419442739579278188618439771 : Int) = (46782855290959664633364788 : Int) * 9 * 46604748842142020957604419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G020082P06LogY ^ 2) * q11EdgeS004G020082P06LogH5)) = N3.frac (46782855290959664633364788) (419442739579278188618439771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (419442739579278188618439771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (419442739579278188618439771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46782855290959664633364788 : Int) * 419442739579278188618439771 = (46782855290959664633364788 : Int) * 419442739579278188618439771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G020082P06LogY ^ 2) * q11EdgeS004G020082P06LogH5)) = q11EdgeS004G020082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P06LogY ^ 2) 4 1 q11EdgeS004G020082P06LogH5 q11EdgeS004G020082P06LogH4 q11EdgeS004G020082P06LogH5_exact hBridge32
theorem q11EdgeS004G020082P06LogH3_exact : hsum (q11EdgeS004G020082P06LogY ^ 2) 3 3 = q11EdgeS004G020082P06LogH3 := by
  have hBridge1 : q11EdgeS004G020082P06LogY = N3.frac (-140675532429) (2058347723123) := rfl
  have hInt2 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140675532429 : Int) * (-140675532429 : Int) * (4236795349285638268873129 : Int) = (19789605424182630640041 : Int) * 2058347723123 * 2058347723123 := rfl
  have hBridge6 : (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogY) = N3.frac (19789605424182630640041) (4236795349285638268873129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P06LogY ^ 2) = (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogY) := pow_two q11EdgeS004G020082P06LogY
  have hBridge8 : (q11EdgeS004G020082P06LogY ^ 2) = N3.frac (19789605424182630640041) (4236795349285638268873129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P06LogH3 = N3.frac (198174860896542892173551864361149858582759714749735) (1382183482043087845598227370404313755022989365299357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P06LogH4 = N3.frac (46782855290959664633364788) (419442739579278188618439771) := rfl
  have hInt19 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (419442739579278188618439771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197454783149012549371175338629187679288998480757051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19789605424182630640041 : Int) * (46782855290959664633364788 : Int) * (197454783149012549371175338629187679288998480757051 : Int) = (102868249647191828910932247423168470537319141812 : Int) * 4236795349285638268873129 * 419442739579278188618439771 := rfl
  have hBridge23 : ((q11EdgeS004G020082P06LogY ^ 2) * q11EdgeS004G020082P06LogH4) = N3.frac (102868249647191828910932247423168470537319141812) (197454783149012549371175338629187679288998480757051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (197454783149012549371175338629187679288998480757051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1382183482043087845598227370404313755022989365299357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 197454783149012549371175338629187679288998480757051 + (102868249647191828910932247423168470537319141812 : Int) * 7) * (1382183482043087845598227370404313755022989365299357 : Int) = (198174860896542892173551864361149858582759714749735 : Int) * 7 * 197454783149012549371175338629187679288998480757051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G020082P06LogY ^ 2) * q11EdgeS004G020082P06LogH4)) = N3.frac (198174860896542892173551864361149858582759714749735) (1382183482043087845598227370404313755022989365299357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1382183482043087845598227370404313755022989365299357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1382183482043087845598227370404313755022989365299357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (198174860896542892173551864361149858582759714749735 : Int) * 1382183482043087845598227370404313755022989365299357 = (198174860896542892173551864361149858582759714749735 : Int) * 1382183482043087845598227370404313755022989365299357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G020082P06LogY ^ 2) * q11EdgeS004G020082P06LogH4)) = q11EdgeS004G020082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P06LogY ^ 2) 3 2 q11EdgeS004G020082P06LogH4 q11EdgeS004G020082P06LogH3 q11EdgeS004G020082P06LogH4_exact hBridge32
theorem q11EdgeS004G020082P06LogH2_exact : hsum (q11EdgeS004G020082P06LogY ^ 2) 2 4 = q11EdgeS004G020082P06LogH2 := by
  have hBridge1 : q11EdgeS004G020082P06LogY = N3.frac (-140675532429) (2058347723123) := rfl
  have hInt2 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140675532429 : Int) * (-140675532429 : Int) * (4236795349285638268873129 : Int) = (19789605424182630640041 : Int) * 2058347723123 * 2058347723123 := rfl
  have hBridge6 : (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogY) = N3.frac (19789605424182630640041) (4236795349285638268873129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P06LogY ^ 2) = (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogY) := pow_two q11EdgeS004G020082P06LogY
  have hBridge8 : (q11EdgeS004G020082P06LogY ^ 2) = N3.frac (19789605424182630640041) (4236795349285638268873129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P06LogH2 = N3.frac (5875637560090258416522280745133768047124578038484607450398765789984063973728) (29280142742897920494524105203274125521549720186919343886932941582640691390265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P06LogH3 = N3.frac (198174860896542892173551864361149858582759714749735) (1382183482043087845598227370404313755022989365299357) := rfl
  have hInt19 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1382183482043087845598227370404313755022989365299357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5856028548579584098904821040654825104309944037383868777386588316528138278053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19789605424182630640041 : Int) * (198174860896542892173551864361149858582759714749735 : Int) * (5856028548579584098904821040654825104309944037383868777386588316528138278053 : Int) = (3921802302134863523491940895788588562926800220147734602435494691185139135 : Int) * 4236795349285638268873129 * 1382183482043087845598227370404313755022989365299357 := rfl
  have hBridge23 : ((q11EdgeS004G020082P06LogY ^ 2) * q11EdgeS004G020082P06LogH3) = N3.frac (3921802302134863523491940895788588562926800220147734602435494691185139135) (5856028548579584098904821040654825104309944037383868777386588316528138278053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5856028548579584098904821040654825104309944037383868777386588316528138278053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29280142742897920494524105203274125521549720186919343886932941582640691390265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5856028548579584098904821040654825104309944037383868777386588316528138278053 + (3921802302134863523491940895788588562926800220147734602435494691185139135 : Int) * 5) * (29280142742897920494524105203274125521549720186919343886932941582640691390265 : Int) = (5875637560090258416522280745133768047124578038484607450398765789984063973728 : Int) * 5 * 5856028548579584098904821040654825104309944037383868777386588316528138278053 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G020082P06LogY ^ 2) * q11EdgeS004G020082P06LogH3)) = N3.frac (5875637560090258416522280745133768047124578038484607450398765789984063973728) (29280142742897920494524105203274125521549720186919343886932941582640691390265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29280142742897920494524105203274125521549720186919343886932941582640691390265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29280142742897920494524105203274125521549720186919343886932941582640691390265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5875637560090258416522280745133768047124578038484607450398765789984063973728 : Int) * 29280142742897920494524105203274125521549720186919343886932941582640691390265 = (5875637560090258416522280745133768047124578038484607450398765789984063973728 : Int) * 29280142742897920494524105203274125521549720186919343886932941582640691390265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G020082P06LogY ^ 2) * q11EdgeS004G020082P06LogH3)) = q11EdgeS004G020082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P06LogY ^ 2) 2 3 q11EdgeS004G020082P06LogH3 q11EdgeS004G020082P06LogH2 q11EdgeS004G020082P06LogH3_exact hBridge32
theorem q11EdgeS004G020082P06LogH1_exact : hsum (q11EdgeS004G020082P06LogY ^ 2) 1 5 = q11EdgeS004G020082P06LogH1 := by
  have hBridge1 : q11EdgeS004G020082P06LogY = N3.frac (-140675532429) (2058347723123) := rfl
  have hInt2 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140675532429 : Int) * (-140675532429 : Int) * (4236795349285638268873129 : Int) = (19789605424182630640041 : Int) * 2058347723123 * 2058347723123 := rfl
  have hBridge6 : (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogY) = N3.frac (19789605424182630640041) (4236795349285638268873129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P06LogY ^ 2) = (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogY) := pow_two q11EdgeS004G020082P06LogY
  have hBridge8 : (q11EdgeS004G020082P06LogY ^ 2) = N3.frac (19789605424182630640041) (4236795349285638268873129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P06LogH1 = N3.frac (124402802246318621744423239562669067486878666278237023504903790220751695218018489784306443597257217729) (372161917798588624855232945872319405699161201066232638532611596158596180484650902550896872681732067555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P06LogH2 = N3.frac (5875637560090258416522280745133768047124578038484607450398765789984063973728) (29280142742897920494524105203274125521549720186919343886932941582640691390265) := rfl
  have hInt19 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29280142742897920494524105203274125521549720186919343886932941582640691390265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124053972599529541618410981957439801899720400355410879510870532052865393494883634183632290893910689185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19789605424182630640041 : Int) * (5875637560090258416522280745133768047124578038484607450398765789984063973728 : Int) * (124053972599529541618410981957439801899720400355410879510870532052865393494883634183632290893910689185 : Int) = (116276548929693375337419201743088529052755307608714664677752722628767241044951866891384234448842848 : Int) * 4236795349285638268873129 * 29280142742897920494524105203274125521549720186919343886932941582640691390265 := rfl
  have hBridge23 : ((q11EdgeS004G020082P06LogY ^ 2) * q11EdgeS004G020082P06LogH2) = N3.frac (116276548929693375337419201743088529052755307608714664677752722628767241044951866891384234448842848) (124053972599529541618410981957439801899720400355410879510870532052865393494883634183632290893910689185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124053972599529541618410981957439801899720400355410879510870532052865393494883634183632290893910689185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (372161917798588624855232945872319405699161201066232638532611596158596180484650902550896872681732067555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124053972599529541618410981957439801899720400355410879510870532052865393494883634183632290893910689185 + (116276548929693375337419201743088529052755307608714664677752722628767241044951866891384234448842848 : Int) * 3) * (372161917798588624855232945872319405699161201066232638532611596158596180484650902550896872681732067555 : Int) = (124402802246318621744423239562669067486878666278237023504903790220751695218018489784306443597257217729 : Int) * 3 * 124053972599529541618410981957439801899720400355410879510870532052865393494883634183632290893910689185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G020082P06LogY ^ 2) * q11EdgeS004G020082P06LogH2)) = N3.frac (124402802246318621744423239562669067486878666278237023504903790220751695218018489784306443597257217729) (372161917798588624855232945872319405699161201066232638532611596158596180484650902550896872681732067555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (372161917798588624855232945872319405699161201066232638532611596158596180484650902550896872681732067555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (372161917798588624855232945872319405699161201066232638532611596158596180484650902550896872681732067555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (124402802246318621744423239562669067486878666278237023504903790220751695218018489784306443597257217729 : Int) * 372161917798588624855232945872319405699161201066232638532611596158596180484650902550896872681732067555 = (124402802246318621744423239562669067486878666278237023504903790220751695218018489784306443597257217729 : Int) * 372161917798588624855232945872319405699161201066232638532611596158596180484650902550896872681732067555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G020082P06LogY ^ 2) * q11EdgeS004G020082P06LogH2)) = q11EdgeS004G020082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P06LogY ^ 2) 1 4 q11EdgeS004G020082P06LogH2 q11EdgeS004G020082P06LogH1 q11EdgeS004G020082P06LogH2_exact hBridge32
theorem q11EdgeS004G020082P06LogH0_exact : hsum (q11EdgeS004G020082P06LogY ^ 2) 0 6 = q11EdgeS004G020082P06LogH0 := by
  have hBridge1 : q11EdgeS004G020082P06LogY = N3.frac (-140675532429) (2058347723123) := rfl
  have hInt2 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140675532429 : Int) * (-140675532429 : Int) * (4236795349285638268873129 : Int) = (19789605424182630640041 : Int) * 2058347723123 * 2058347723123 := rfl
  have hBridge6 : (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogY) = N3.frac (19789605424182630640041) (4236795349285638268873129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P06LogY ^ 2) = (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogY) := pow_two q11EdgeS004G020082P06LogY
  have hBridge8 : (q11EdgeS004G020082P06LogY ^ 2) = N3.frac (19789605424182630640041) (4236795349285638268873129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P06LogH0 = N3.frac (526411921626800518878584038587650743632467033963217825119576774106010996128228280903482572226126938382430238391133062438238828) (525591294170094763497149778052375327578460673620639462930342786636496813046443668821234038272088434511322100086399077717409865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P06LogH1 = N3.frac (124402802246318621744423239562669067486878666278237023504903790220751695218018489784306443597257217729) (372161917798588624855232945872319405699161201066232638532611596158596180484650902550896872681732067555) := rfl
  have hInt19 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (372161917798588624855232945872319405699161201066232638532611596158596180484650902550896872681732067555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (525591294170094763497149778052375327578460673620639462930342786636496813046443668821234038272088434511322100086399077717409865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19789605424182630640041 : Int) * (124402802246318621744423239562669067486878666278237023504903790220751695218018489784306443597257217729 : Int) * (525591294170094763497149778052375327578460673620639462930342786636496813046443668821234038272088434511322100086399077717409865 : Int) = (820627456705755381434260535275416054006360342578362189233987469514183081784612082248533954038503871108138304733984720828963 : Int) * 4236795349285638268873129 * 372161917798588624855232945872319405699161201066232638532611596158596180484650902550896872681732067555 := rfl
  have hBridge23 : ((q11EdgeS004G020082P06LogY ^ 2) * q11EdgeS004G020082P06LogH1) = N3.frac (820627456705755381434260535275416054006360342578362189233987469514183081784612082248533954038503871108138304733984720828963) (525591294170094763497149778052375327578460673620639462930342786636496813046443668821234038272088434511322100086399077717409865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (525591294170094763497149778052375327578460673620639462930342786636496813046443668821234038272088434511322100086399077717409865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (525591294170094763497149778052375327578460673620639462930342786636496813046443668821234038272088434511322100086399077717409865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 525591294170094763497149778052375327578460673620639462930342786636496813046443668821234038272088434511322100086399077717409865 + (820627456705755381434260535275416054006360342578362189233987469514183081784612082248533954038503871108138304733984720828963 : Int) * 1) * (525591294170094763497149778052375327578460673620639462930342786636496813046443668821234038272088434511322100086399077717409865 : Int) = (526411921626800518878584038587650743632467033963217825119576774106010996128228280903482572226126938382430238391133062438238828 : Int) * 1 * 525591294170094763497149778052375327578460673620639462930342786636496813046443668821234038272088434511322100086399077717409865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G020082P06LogY ^ 2) * q11EdgeS004G020082P06LogH1)) = N3.frac (526411921626800518878584038587650743632467033963217825119576774106010996128228280903482572226126938382430238391133062438238828) (525591294170094763497149778052375327578460673620639462930342786636496813046443668821234038272088434511322100086399077717409865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (525591294170094763497149778052375327578460673620639462930342786636496813046443668821234038272088434511322100086399077717409865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (525591294170094763497149778052375327578460673620639462930342786636496813046443668821234038272088434511322100086399077717409865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (526411921626800518878584038587650743632467033963217825119576774106010996128228280903482572226126938382430238391133062438238828 : Int) * 525591294170094763497149778052375327578460673620639462930342786636496813046443668821234038272088434511322100086399077717409865 = (526411921626800518878584038587650743632467033963217825119576774106010996128228280903482572226126938382430238391133062438238828 : Int) * 525591294170094763497149778052375327578460673620639462930342786636496813046443668821234038272088434511322100086399077717409865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G020082P06LogY ^ 2) * q11EdgeS004G020082P06LogH1)) = q11EdgeS004G020082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P06LogY ^ 2) 0 5 q11EdgeS004G020082P06LogH1 q11EdgeS004G020082P06LogH0 q11EdgeS004G020082P06LogH1_exact hBridge32
theorem q11EdgeS004G020082P06LogP0_exact : (q11EdgeS004G020082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G020082P06LogP0 := by
  have hBridge1 : q11EdgeS004G020082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G020082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G020082P06LogP1_exact : (q11EdgeS004G020082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G020082P06LogP1 := by
  have hBridge1 : q11EdgeS004G020082P06LogP1 = N3.frac (19789605424182630640041) (4236795349285638268873129) := rfl
  have hBridge2 : q11EdgeS004G020082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G020082P06LogY = N3.frac (-140675532429) (2058347723123) := rfl
  have hInt4 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140675532429 : Int) * (-140675532429 : Int) * (4236795349285638268873129 : Int) = (19789605424182630640041 : Int) * 2058347723123 * 2058347723123 := rfl
  have hBridge8 : (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogY) = N3.frac (19789605424182630640041) (4236795349285638268873129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P06LogY ^ 2) = (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogY) := pow_two q11EdgeS004G020082P06LogY
  have hBridge10 : (q11EdgeS004G020082P06LogY ^ 2) = N3.frac (19789605424182630640041) (4236795349285638268873129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19789605424182630640041 : Int) * (4236795349285638268873129 : Int) = (19789605424182630640041 : Int) * 1 * 4236795349285638268873129 := rfl
  have hBridge15 : (q11EdgeS004G020082P06LogP0 * (q11EdgeS004G020082P06LogY ^ 2)) = N3.frac (19789605424182630640041) (4236795349285638268873129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19789605424182630640041 : Int) * 4236795349285638268873129 = (19789605424182630640041 : Int) * 4236795349285638268873129 := rfl
  have hBridge19 : (q11EdgeS004G020082P06LogP0 * (q11EdgeS004G020082P06LogY ^ 2)) = q11EdgeS004G020082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P06LogY ^ 2) 0 q11EdgeS004G020082P06LogP0 q11EdgeS004G020082P06LogP1 q11EdgeS004G020082P06LogP0_exact hBridge19
theorem q11EdgeS004G020082P06LogP2_exact : (q11EdgeS004G020082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G020082P06LogP2 := by
  have hBridge1 : q11EdgeS004G020082P06LogP2 = N3.frac (391628482844838596385521284315449785312481681) (17950434831728413579197758057198879935363498250641) := rfl
  have hBridge2 : q11EdgeS004G020082P06LogP1 = N3.frac (19789605424182630640041) (4236795349285638268873129) := rfl
  have hBridge3 : q11EdgeS004G020082P06LogY = N3.frac (-140675532429) (2058347723123) := rfl
  have hInt4 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140675532429 : Int) * (-140675532429 : Int) * (4236795349285638268873129 : Int) = (19789605424182630640041 : Int) * 2058347723123 * 2058347723123 := rfl
  have hBridge8 : (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogY) = N3.frac (19789605424182630640041) (4236795349285638268873129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P06LogY ^ 2) = (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogY) := pow_two q11EdgeS004G020082P06LogY
  have hBridge10 : (q11EdgeS004G020082P06LogY ^ 2) = N3.frac (19789605424182630640041) (4236795349285638268873129) := hBridge9.trans hBridge8
  have hInt11 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17950434831728413579197758057198879935363498250641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19789605424182630640041 : Int) * (19789605424182630640041 : Int) * (17950434831728413579197758057198879935363498250641 : Int) = (391628482844838596385521284315449785312481681 : Int) * 4236795349285638268873129 * 4236795349285638268873129 := rfl
  have hBridge15 : (q11EdgeS004G020082P06LogP1 * (q11EdgeS004G020082P06LogY ^ 2)) = N3.frac (391628482844838596385521284315449785312481681) (17950434831728413579197758057198879935363498250641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17950434831728413579197758057198879935363498250641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17950434831728413579197758057198879935363498250641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (391628482844838596385521284315449785312481681 : Int) * 17950434831728413579197758057198879935363498250641 = (391628482844838596385521284315449785312481681 : Int) * 17950434831728413579197758057198879935363498250641 := rfl
  have hBridge19 : (q11EdgeS004G020082P06LogP1 * (q11EdgeS004G020082P06LogY ^ 2)) = q11EdgeS004G020082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P06LogY ^ 2) 1 q11EdgeS004G020082P06LogP1 q11EdgeS004G020082P06LogP2 q11EdgeS004G020082P06LogP1_exact hBridge19
theorem q11EdgeS004G020082P06LogP3_exact : (q11EdgeS004G020082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G020082P06LogP3 := by
  have hBridge1 : q11EdgeS004G020082P06LogP3 = N3.frac (7750173148370632197915697464507699019759481938054652314587117588921) (76052318812721871414348325203309416939090182303686607498527120993871925689) := rfl
  have hBridge2 : q11EdgeS004G020082P06LogP2 = N3.frac (391628482844838596385521284315449785312481681) (17950434831728413579197758057198879935363498250641) := rfl
  have hBridge3 : q11EdgeS004G020082P06LogY = N3.frac (-140675532429) (2058347723123) := rfl
  have hInt4 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140675532429 : Int) * (-140675532429 : Int) * (4236795349285638268873129 : Int) = (19789605424182630640041 : Int) * 2058347723123 * 2058347723123 := rfl
  have hBridge8 : (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogY) = N3.frac (19789605424182630640041) (4236795349285638268873129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P06LogY ^ 2) = (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogY) := pow_two q11EdgeS004G020082P06LogY
  have hBridge10 : (q11EdgeS004G020082P06LogY ^ 2) = N3.frac (19789605424182630640041) (4236795349285638268873129) := hBridge9.trans hBridge8
  have hInt11 : (17950434831728413579197758057198879935363498250641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (76052318812721871414348325203309416939090182303686607498527120993871925689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (391628482844838596385521284315449785312481681 : Int) * (19789605424182630640041 : Int) * (76052318812721871414348325203309416939090182303686607498527120993871925689 : Int) = (7750173148370632197915697464507699019759481938054652314587117588921 : Int) * 17950434831728413579197758057198879935363498250641 * 4236795349285638268873129 := rfl
  have hBridge15 : (q11EdgeS004G020082P06LogP2 * (q11EdgeS004G020082P06LogY ^ 2)) = N3.frac (7750173148370632197915697464507699019759481938054652314587117588921) (76052318812721871414348325203309416939090182303686607498527120993871925689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (76052318812721871414348325203309416939090182303686607498527120993871925689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (76052318812721871414348325203309416939090182303686607498527120993871925689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7750173148370632197915697464507699019759481938054652314587117588921 : Int) * 76052318812721871414348325203309416939090182303686607498527120993871925689 = (7750173148370632197915697464507699019759481938054652314587117588921 : Int) * 76052318812721871414348325203309416939090182303686607498527120993871925689 := rfl
  have hBridge19 : (q11EdgeS004G020082P06LogP2 * (q11EdgeS004G020082P06LogY ^ 2)) = q11EdgeS004G020082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P06LogY ^ 2) 2 q11EdgeS004G020082P06LogP2 q11EdgeS004G020082P06LogP3 q11EdgeS004G020082P06LogP2_exact hBridge19
theorem q11EdgeS004G020082P06LogP4_exact : (q11EdgeS004G020082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G020082P06LogP4 := by
  have hBridge1 : q11EdgeS004G020082P06LogP4 = N3.frac (153372868575350038788697028652957754425295688889707241945412876824887591273421970960585761) (322218110648128679528340212876467017921351689234833453274988394942507515571126322554889067256910881) := rfl
  have hBridge2 : q11EdgeS004G020082P06LogP3 = N3.frac (7750173148370632197915697464507699019759481938054652314587117588921) (76052318812721871414348325203309416939090182303686607498527120993871925689) := rfl
  have hBridge3 : q11EdgeS004G020082P06LogY = N3.frac (-140675532429) (2058347723123) := rfl
  have hInt4 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140675532429 : Int) * (-140675532429 : Int) * (4236795349285638268873129 : Int) = (19789605424182630640041 : Int) * 2058347723123 * 2058347723123 := rfl
  have hBridge8 : (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogY) = N3.frac (19789605424182630640041) (4236795349285638268873129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P06LogY ^ 2) = (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogY) := pow_two q11EdgeS004G020082P06LogY
  have hBridge10 : (q11EdgeS004G020082P06LogY ^ 2) = N3.frac (19789605424182630640041) (4236795349285638268873129) := hBridge9.trans hBridge8
  have hInt11 : (76052318812721871414348325203309416939090182303686607498527120993871925689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (322218110648128679528340212876467017921351689234833453274988394942507515571126322554889067256910881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7750173148370632197915697464507699019759481938054652314587117588921 : Int) * (19789605424182630640041 : Int) * (322218110648128679528340212876467017921351689234833453274988394942507515571126322554889067256910881 : Int) = (153372868575350038788697028652957754425295688889707241945412876824887591273421970960585761 : Int) * 76052318812721871414348325203309416939090182303686607498527120993871925689 * 4236795349285638268873129 := rfl
  have hBridge15 : (q11EdgeS004G020082P06LogP3 * (q11EdgeS004G020082P06LogY ^ 2)) = N3.frac (153372868575350038788697028652957754425295688889707241945412876824887591273421970960585761) (322218110648128679528340212876467017921351689234833453274988394942507515571126322554889067256910881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (322218110648128679528340212876467017921351689234833453274988394942507515571126322554889067256910881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (322218110648128679528340212876467017921351689234833453274988394942507515571126322554889067256910881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (153372868575350038788697028652957754425295688889707241945412876824887591273421970960585761 : Int) * 322218110648128679528340212876467017921351689234833453274988394942507515571126322554889067256910881 = (153372868575350038788697028652957754425295688889707241945412876824887591273421970960585761 : Int) * 322218110648128679528340212876467017921351689234833453274988394942507515571126322554889067256910881 := rfl
  have hBridge19 : (q11EdgeS004G020082P06LogP3 * (q11EdgeS004G020082P06LogY ^ 2)) = q11EdgeS004G020082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P06LogY ^ 2) 3 q11EdgeS004G020082P06LogP3 q11EdgeS004G020082P06LogP4 q11EdgeS004G020082P06LogP3_exact hBridge19
theorem q11EdgeS004G020082P06LogP5_exact : (q11EdgeS004G020082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G020082P06LogP5 := by
  have hBridge1 : q11EdgeS004G020082P06LogP5 = N3.frac (3035188551881196865464249461542850105317016158413992824757628225386842970133338820234522326891571157115701056201) (1365172192649596788304285137798377474229767983430232371247643601653238475445308230704503995511918011717719740484153448616649) := rfl
  have hBridge2 : q11EdgeS004G020082P06LogP4 = N3.frac (153372868575350038788697028652957754425295688889707241945412876824887591273421970960585761) (322218110648128679528340212876467017921351689234833453274988394942507515571126322554889067256910881) := rfl
  have hBridge3 : q11EdgeS004G020082P06LogY = N3.frac (-140675532429) (2058347723123) := rfl
  have hInt4 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140675532429 : Int) * (-140675532429 : Int) * (4236795349285638268873129 : Int) = (19789605424182630640041 : Int) * 2058347723123 * 2058347723123 := rfl
  have hBridge8 : (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogY) = N3.frac (19789605424182630640041) (4236795349285638268873129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P06LogY ^ 2) = (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogY) := pow_two q11EdgeS004G020082P06LogY
  have hBridge10 : (q11EdgeS004G020082P06LogY ^ 2) = N3.frac (19789605424182630640041) (4236795349285638268873129) := hBridge9.trans hBridge8
  have hInt11 : (322218110648128679528340212876467017921351689234833453274988394942507515571126322554889067256910881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1365172192649596788304285137798377474229767983430232371247643601653238475445308230704503995511918011717719740484153448616649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (153372868575350038788697028652957754425295688889707241945412876824887591273421970960585761 : Int) * (19789605424182630640041 : Int) * (1365172192649596788304285137798377474229767983430232371247643601653238475445308230704503995511918011717719740484153448616649 : Int) = (3035188551881196865464249461542850105317016158413992824757628225386842970133338820234522326891571157115701056201 : Int) * 322218110648128679528340212876467017921351689234833453274988394942507515571126322554889067256910881 * 4236795349285638268873129 := rfl
  have hBridge15 : (q11EdgeS004G020082P06LogP4 * (q11EdgeS004G020082P06LogY ^ 2)) = N3.frac (3035188551881196865464249461542850105317016158413992824757628225386842970133338820234522326891571157115701056201) (1365172192649596788304285137798377474229767983430232371247643601653238475445308230704503995511918011717719740484153448616649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1365172192649596788304285137798377474229767983430232371247643601653238475445308230704503995511918011717719740484153448616649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1365172192649596788304285137798377474229767983430232371247643601653238475445308230704503995511918011717719740484153448616649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3035188551881196865464249461542850105317016158413992824757628225386842970133338820234522326891571157115701056201 : Int) * 1365172192649596788304285137798377474229767983430232371247643601653238475445308230704503995511918011717719740484153448616649 = (3035188551881196865464249461542850105317016158413992824757628225386842970133338820234522326891571157115701056201 : Int) * 1365172192649596788304285137798377474229767983430232371247643601653238475445308230704503995511918011717719740484153448616649 := rfl
  have hBridge19 : (q11EdgeS004G020082P06LogP4 * (q11EdgeS004G020082P06LogY ^ 2)) = q11EdgeS004G020082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P06LogY ^ 2) 4 q11EdgeS004G020082P06LogP4 q11EdgeS004G020082P06LogP5 q11EdgeS004G020082P06LogP4_exact hBridge19
theorem q11EdgeS004G020082P06LogP6_exact : (q11EdgeS004G020082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G020082P06LogP6 := by
  have hBridge1 : q11EdgeS004G020082P06LogP6 = N3.frac (60065183829725157320278288340370324700365854538126566560540127571526829333486518056598677108154280285022946083789973889608408341944241) (5783955196791889081235097457499538240477250402576282663016885101659214761087129400705310350108476577358859400691126972535712958963776032761138124721) := rfl
  have hBridge2 : q11EdgeS004G020082P06LogP5 = N3.frac (3035188551881196865464249461542850105317016158413992824757628225386842970133338820234522326891571157115701056201) (1365172192649596788304285137798377474229767983430232371247643601653238475445308230704503995511918011717719740484153448616649) := rfl
  have hBridge3 : q11EdgeS004G020082P06LogY = N3.frac (-140675532429) (2058347723123) := rfl
  have hInt4 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140675532429 : Int) * (-140675532429 : Int) * (4236795349285638268873129 : Int) = (19789605424182630640041 : Int) * 2058347723123 * 2058347723123 := rfl
  have hBridge8 : (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogY) = N3.frac (19789605424182630640041) (4236795349285638268873129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P06LogY ^ 2) = (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogY) := pow_two q11EdgeS004G020082P06LogY
  have hBridge10 : (q11EdgeS004G020082P06LogY ^ 2) = N3.frac (19789605424182630640041) (4236795349285638268873129) := hBridge9.trans hBridge8
  have hInt11 : (1365172192649596788304285137798377474229767983430232371247643601653238475445308230704503995511918011717719740484153448616649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5783955196791889081235097457499538240477250402576282663016885101659214761087129400705310350108476577358859400691126972535712958963776032761138124721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3035188551881196865464249461542850105317016158413992824757628225386842970133338820234522326891571157115701056201 : Int) * (19789605424182630640041 : Int) * (5783955196791889081235097457499538240477250402576282663016885101659214761087129400705310350108476577358859400691126972535712958963776032761138124721 : Int) = (60065183829725157320278288340370324700365854538126566560540127571526829333486518056598677108154280285022946083789973889608408341944241 : Int) * 1365172192649596788304285137798377474229767983430232371247643601653238475445308230704503995511918011717719740484153448616649 * 4236795349285638268873129 := rfl
  have hBridge15 : (q11EdgeS004G020082P06LogP5 * (q11EdgeS004G020082P06LogY ^ 2)) = N3.frac (60065183829725157320278288340370324700365854538126566560540127571526829333486518056598677108154280285022946083789973889608408341944241) (5783955196791889081235097457499538240477250402576282663016885101659214761087129400705310350108476577358859400691126972535712958963776032761138124721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5783955196791889081235097457499538240477250402576282663016885101659214761087129400705310350108476577358859400691126972535712958963776032761138124721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5783955196791889081235097457499538240477250402576282663016885101659214761087129400705310350108476577358859400691126972535712958963776032761138124721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60065183829725157320278288340370324700365854538126566560540127571526829333486518056598677108154280285022946083789973889608408341944241 : Int) * 5783955196791889081235097457499538240477250402576282663016885101659214761087129400705310350108476577358859400691126972535712958963776032761138124721 = (60065183829725157320278288340370324700365854538126566560540127571526829333486518056598677108154280285022946083789973889608408341944241 : Int) * 5783955196791889081235097457499538240477250402576282663016885101659214761087129400705310350108476577358859400691126972535712958963776032761138124721 := rfl
  have hBridge19 : (q11EdgeS004G020082P06LogP5 * (q11EdgeS004G020082P06LogY ^ 2)) = q11EdgeS004G020082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P06LogY ^ 2) 5 q11EdgeS004G020082P06LogP5 q11EdgeS004G020082P06LogP6 q11EdgeS004G020082P06LogP5_exact hBridge19
def q11EdgeS004G020082P06LogPositive : QI := ⟨((611598882603 : Rat) / 1099511627776), ((611598882605 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G020082P06LogPositive_exact : logPos q11EdgeS004G020082P06LogArgument q11EdgeS004G020082P06LogK = q11EdgeS004G020082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G020082P06LogArgument q11EdgeS004G020082P06LogK q11EdgeS004G020082P06LogDown q11EdgeS004G020082P06LogUp q11EdgeS004G020082P06LogY q11EdgeS004G020082P06LogH0 q11EdgeS004G020082P06LogP6 q11EdgeS004G020082P06LogPositive
    q11EdgeS004G020082P06LogDown_exact q11EdgeS004G020082P06LogUp_exact q11EdgeS004G020082P06LogY_exact q11EdgeS004G020082P06LogH0_exact q11EdgeS004G020082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P06LogDown = N3.frac (958836095347) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G020082P06LogUp = N3.frac (239709023837) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G020082P06LogY = N3.frac (-140675532429) (2058347723123) := rfl
  have hBridge7 : q11EdgeS004G020082P06LogH0 = N3.frac (526411921626800518878584038587650743632467033963217825119576774106010996128228280903482572226126938382430238391133062438238828) (525591294170094763497149778052375327578460673620639462930342786636496813046443668821234038272088434511322100086399077717409865) := rfl
  have hBridge8 : q11EdgeS004G020082P06LogP6 = N3.frac (60065183829725157320278288340370324700365854538126566560540127571526829333486518056598677108154280285022946083789973889608408341944241) (5783955196791889081235097457499538240477250402576282663016885101659214761087129400705310350108476577358859400691126972535712958963776032761138124721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (958836095347 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 958836095346 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G020082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2058347723123 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2058347723122 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-140675532429 : Int) * 1 < (0 : Int) * 2058347723123 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140675532428 rfl
  have hBridge16 : q11EdgeS004G020082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G020082P06LogY) = N3.frac (140675532429) (2058347723123) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-140675532429) (2058347723123))
  have hInt18 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (525591294170094763497149778052375327578460673620639462930342786636496813046443668821234038272088434511322100086399077717409865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1081849643648285460321503418554211552962945796684240067181952636423140206587193126970665747992459870338481339877310263199557719639728808395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-140675532429 : Int) * (526411921626800518878584038587650743632467033963217825119576774106010996128228280903482572226126938382430238391133062438238828 : Int) * (1081849643648285460321503418554211552962945796684240067181952636423140206587193126970665747992459870338481339877310263199557719639728808395 : Int) = (-74053277351823182829018275633938849544795081493566093550799873288505357369667170972552784008232854841488049804622039911084548057960953212 : Int) * 2058347723123 * 525591294170094763497149778052375327578460673620639462930342786636496813046443668821234038272088434511322100086399077717409865 := rfl
  have hBridge22 : (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogH0) = N3.frac (-74053277351823182829018275633938849544795081493566093550799873288505357369667170972552784008232854841488049804622039911084548057960953212) (1081849643648285460321503418554211552962945796684240067181952636423140206587193126970665747992459870338481339877310263199557719639728808395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1081849643648285460321503418554211552962945796684240067181952636423140206587193126970665747992459870338481339877310263199557719639728808395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1081849643648285460321503418554211552962945796684240067181952636423140206587193126970665747992459870338481339877310263199557719639728808395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-74053277351823182829018275633938849544795081493566093550799873288505357369667170972552784008232854841488049804622039911084548057960953212 : Int) * (1081849643648285460321503418554211552962945796684240067181952636423140206587193126970665747992459870338481339877310263199557719639728808395 : Int) = (-148106554703646365658036551267877699089590162987132187101599746577010714739334341945105568016465709682976099609244079822169096115921906424 : Int) * 1 * 1081849643648285460321503418554211552962945796684240067181952636423140206587193126970665747992459870338481339877310263199557719639728808395 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogH0)) = N3.frac (-148106554703646365658036551267877699089590162987132187101599746577010714739334341945105568016465709682976099609244079822169096115921906424) (1081849643648285460321503418554211552962945796684240067181952636423140206587193126970665747992459870338481339877310263199557719639728808395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5783955196791889081235097457499538240477250402576282663016885101659214761087129400705310350108476577358859400691126972535712958963776032761138124721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11905391009962028284434227236319180798110218003022426552742064527103945092955765222161847069440868739068784220304865536507776922886573530468406513937580349623683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140675532429 : Int) * (60065183829725157320278288340370324700365854538126566560540127571526829333486518056598677108154280285022946083789973889608408341944241 : Int) * (11905391009962028284434227236319180798110218003022426552742064527103945092955765222161847069440868739068784220304865536507776922886573530468406513937580349623683 : Int) = (8449701715692347782765935090730378202255576478242520631093689707944119496946431126505341258966657396570900814819315023132670913818251195705291389 : Int) * 2058347723123 * 5783955196791889081235097457499538240477250402576282663016885101659214761087129400705310350108476577358859400691126972535712958963776032761138124721 := rfl
  have hBridge32 : ((-q11EdgeS004G020082P06LogY) * q11EdgeS004G020082P06LogP6) = N3.frac (8449701715692347782765935090730378202255576478242520631093689707944119496946431126505341258966657396570900814819315023132670913818251195705291389) (11905391009962028284434227236319180798110218003022426552742064527103945092955765222161847069440868739068784220304865536507776922886573530468406513937580349623683) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2058347723123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-140675532429 : Int) * (-140675532429 : Int) * (4236795349285638268873129 : Int) = (19789605424182630640041 : Int) * 2058347723123 * 2058347723123 := rfl
  have hBridge37 : (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogY) = N3.frac (19789605424182630640041) (4236795349285638268873129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G020082P06LogY ^ 2) = (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogY) := pow_two q11EdgeS004G020082P06LogY
  have hBridge39 : (q11EdgeS004G020082P06LogY ^ 2) = N3.frac (19789605424182630640041) (4236795349285638268873129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4236795349285638268873129 - (19789605424182630640041 : Int) * 1) * (4236795349285638268873129 : Int) = (4217005743861455638233088 : Int) * 1 * 4236795349285638268873129 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G020082P06LogY ^ 2)) = N3.frac (4217005743861455638233088) (4236795349285638268873129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (11905391009962028284434227236319180798110218003022426552742064527103945092955765222161847069440868739068784220304865536507776922886573530468406513937580349623683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4236795349285638268873129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (11849782237037113593559613275333295713264698780737091025963811727863120126097104175150765750946284505754133607326889610799832602178092694241526839021505427275776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4217005743861455638233088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8449701715692347782765935090730378202255576478242520631093689707944119496946431126505341258966657396570900814819315023132670913818251195705291389 : Int) * 4236795349285638268873129 * (11849782237037113593559613275333295713264698780737091025963811727863120126097104175150765750946284505754133607326889610799832602178092694241526839021505427275776 : Int) = (8449701715692347782765935090730378202255576478242520631093689707944119496946431126505341258966657396570900814819315023132670913818251195705291389 : Int) * 11905391009962028284434227236319180798110218003022426552742064527103945092955765222161847069440868739068784220304865536507776922886573530468406513937580349623683 * (4217005743861455638233088 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G020082P06LogY) * q11EdgeS004G020082P06LogP6) / ((1 : Rat) - (q11EdgeS004G020082P06LogY ^ 2))) = N3.frac (8449701715692347782765935090730378202255576478242520631093689707944119496946431126505341258966657396570900814819315023132670913818251195705291389) (11849782237037113593559613275333295713264698780737091025963811727863120126097104175150765750946284505754133607326889610799832602178092694241526839021505427275776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (11849782237037113593559613275333295713264698780737091025963811727863120126097104175150765750946284505754133607326889610799832602178092694241526839021505427275776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (5924891118518556796779806637666647856632349390368545512981905863931560063048552087575382875473142252877066803663444805399916301089046347120763419510752713637888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8449701715692347782765935090730378202255576478242520631093689707944119496946431126505341258966657396570900814819315023132670913818251195705291389 : Int) * (5924891118518556796779806637666647856632349390368545512981905863931560063048552087575382875473142252877066803663444805399916301089046347120763419510752713637888 : Int) = (8449701715692347782765935090730378202255576478242520631093689707944119496946431126505341258966657396570900814819315023132670913818251195705291389 : Int) * 1 * 11849782237037113593559613275333295713264698780737091025963811727863120126097104175150765750946284505754133607326889610799832602178092694241526839021505427275776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G020082P06LogY) * q11EdgeS004G020082P06LogP6) / ((1 : Rat) - (q11EdgeS004G020082P06LogY ^ 2)))) = N3.frac (8449701715692347782765935090730378202255576478242520631093689707944119496946431126505341258966657396570900814819315023132670913818251195705291389) (5924891118518556796779806637666647856632349390368545512981905863931560063048552087575382875473142252877066803663444805399916301089046347120763419510752713637888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G020082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G020082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G020082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G020082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((239709023837 : Int) * 1099511627776 - (958836095347 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G020082P06LogUp - q11EdgeS004G020082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (958836095347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (958836095347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (958836095347 : Int) = (1 : Int) * 1099511627776 * (958836095347 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G020082P06LogUp - q11EdgeS004G020082P06LogDown) / q11EdgeS004G020082P06LogDown) = N3.frac (1) (958836095347) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1081849643648285460321503418554211552962945796684240067181952636423140206587193126970665747992459870338481339877310263199557719639728808395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5924891118518556796779806637666647856632349390368545512981905863931560063048552087575382875473142252877066803663444805399916301089046347120763419510752713637888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2281083080629644366760225555501659424803454515291890022498033757613650624273692553716522407057159767357670719410426250078967775919282843641493916511639794750586880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-148106554703646365658036551267877699089590162987132187101599746577010714739334341945105568016465709682976099609244079822169096115921906424 : Int) * 5924891118518556796779806637666647856632349390368545512981905863931560063048552087575382875473142252877066803663444805399916301089046347120763419510752713637888 - (8449701715692347782765935090730378202255576478242520631093689707944119496946431126505341258966657396570900814819315023132670913818251195705291389 : Int) * 1081849643648285460321503418554211552962945796684240067181952636423140206587193126970665747992459870338481339877310263199557719639728808395) * (2281083080629644366760225555501659424803454515291890022498033757613650624273692553716522407057159767357670719410426250078967775919282843641493916511639794750586880 : Int) = (-312283095944407059950036317692717804715368583530690097520741619241886682852328774040200081265736733288363977394005306529341675248589287301067405608775958455463421 : Int) * 1081849643648285460321503418554211552962945796684240067181952636423140206587193126970665747992459870338481339877310263199557719639728808395 * 5924891118518556796779806637666647856632349390368545512981905863931560063048552087575382875473142252877066803663444805399916301089046347120763419510752713637888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082P06LogY) * q11EdgeS004G020082P06LogP6) / ((1 : Rat) - (q11EdgeS004G020082P06LogY ^ 2))))) = N3.frac (-312283095944407059950036317692717804715368583530690097520741619241886682852328774040200081265736733288363977394005306529341675248589287301067405608775958455463421) (2281083080629644366760225555501659424803454515291890022498033757613650624273692553716522407057159767357670719410426250078967775919282843641493916511639794750586880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G020082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2281083080629644366760225555501659424803454515291890022498033757613650624273692553716522407057159767357670719410426250078967775919282843641493916511639794750586880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (217541034758533894229910426664510672073693706063450815439036727677693426539773230907108536439624764190451690617601990707299020378044399608754531527675609088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-312283095944407059950036317692717804715368583530690097520741619241886682852328774040200081265736733288363977394005306529341675248589287301067405608775958455463421 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2281083080629644366760225555501659424803454515291890022498033757613650624273692553716522407057159767357670719410426250078967775919282843641493916511639794750586880) * (217541034758533894229910426664510672073693706063450815439036727677693426539773230907108536439624764190451690617601990707299020378044399608754531527675609088000000000000000000000 : Int) = (121006318093969853273558572425405162757077728393619053976012244425889528326922182665564912078540104941358230921954877738908932719903960739375132284927229361812399708811392103571 : Int) * 2281083080629644366760225555501659424803454515291890022498033757613650624273692553716522407057159767357670719410426250078967775919282843641493916511639794750586880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082P06LogY) * q11EdgeS004G020082P06LogP6) / ((1 : Rat) - (q11EdgeS004G020082P06LogY ^ 2))))) + ((q11EdgeS004G020082P06LogK : Rat) * L2.lo)) = N3.frac (121006318093969853273558572425405162757077728393619053976012244425889528326922182665564912078540104941358230921954877738908932719903960739375132284927229361812399708811392103571) (217541034758533894229910426664510672073693706063450815439036727677693426539773230907108536439624764190451690617601990707299020378044399608754531527675609088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1081849643648285460321503418554211552962945796684240067181952636423140206587193126970665747992459870338481339877310263199557719639728808395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5924891118518556796779806637666647856632349390368545512981905863931560063048552087575382875473142252877066803663444805399916301089046347120763419510752713637888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2281083080629644366760225555501659424803454515291890022498033757613650624273692553716522407057159767357670719410426250078967775919282843641493916511639794750586880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-148106554703646365658036551267877699089590162987132187101599746577010714739334341945105568016465709682976099609244079822169096115921906424 : Int) * 5924891118518556796779806637666647856632349390368545512981905863931560063048552087575382875473142252877066803663444805399916301089046347120763419510752713637888 + (8449701715692347782765935090730378202255576478242520631093689707944119496946431126505341258966657396570900814819315023132670913818251195705291389 : Int) * 1081849643648285460321503418554211552962945796684240067181952636423140206587193126970665747992459870338481339877310263199557719639728808395) * (2281083080629644366760225555501659424803454515291890022498033757613650624273692553716522407057159767357670719410426250078967775919282843641493916511639794750586880 : Int) = (-312283095944400553679715234584925074945348721139474360726853372501000740711253657068187432513769324175594573067809946935714264376021475144463765555355265381093891 : Int) * 1081849643648285460321503418554211552962945796684240067181952636423140206587193126970665747992459870338481339877310263199557719639728808395 * 5924891118518556796779806637666647856632349390368545512981905863931560063048552087575382875473142252877066803663444805399916301089046347120763419510752713637888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082P06LogY) * q11EdgeS004G020082P06LogP6) / ((1 : Rat) - (q11EdgeS004G020082P06LogY ^ 2))))) = N3.frac (-312283095944400553679715234584925074945348721139474360726853372501000740711253657068187432513769324175594573067809946935714264376021475144463765555355265381093891) (2281083080629644366760225555501659424803454515291890022498033757613650624273692553716522407057159767357670719410426250078967775919282843641493916511639794750586880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2281083080629644366760225555501659424803454515291890022498033757613650624273692553716522407057159767357670719410426250078967775919282843641493916511639794750586880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (958836095347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2281083080629644366760225555501659424803454515291890022498033757613650624273692553716522407057159767357670719410426250078967775919282843641493916511639794750586880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-312283095944400553679715234584925074945348721139474360726853372501000740711253657068187432513769324175594573067809946935714264376021475144463765555355265381093891 : Int) * 958836095347 + (1 : Int) * 2281083080629644366760225555501659424803454515291890022498033757613650624273692553716522407057159767357670719410426250078967775919282843641493916511639794750586880) * (2281083080629644366760225555501659424803454515291890022498033757613650624273692553716522407057159767357670719410426250078967775919282843641493916511639794750586880 : Int) = (-312283095942021541154322010813505855577288541569277253989404680621495164030366173878471117248348531886839376755389503899513658560783201747975075822560090853134851 : Int) * 2281083080629644366760225555501659424803454515291890022498033757613650624273692553716522407057159767357670719410426250078967775919282843641493916511639794750586880 * 958836095347 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082P06LogY) * q11EdgeS004G020082P06LogP6) / ((1 : Rat) - (q11EdgeS004G020082P06LogY ^ 2))))) + ((q11EdgeS004G020082P06LogUp - q11EdgeS004G020082P06LogDown) / q11EdgeS004G020082P06LogDown)) = N3.frac (-312283095942021541154322010813505855577288541569277253989404680621495164030366173878471117248348531886839376755389503899513658560783201747975075822560090853134851) (2281083080629644366760225555501659424803454515291890022498033757613650624273692553716522407057159767357670719410426250078967775919282843641493916511639794750586880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G020082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2281083080629644366760225555501659424803454515291890022498033757613650624273692553716522407057159767357670719410426250078967775919282843641493916511639794750586880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (217541034758533894229910426664510672073693706063450815439036727677693426539773230907108536439624764190451690617601990707299020378044399608754531527675609088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-312283095942021541154322010813505855577288541569277253989404680621495164030366173878471117248348531886839376755389503899513658560783201747975075822560090853134851 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2281083080629644366760225555501659424803454515291890022498033757613650624273692553716522407057159767357670719410426250078967775919282843641493916511639794750586880) * (217541034758533894229910426664510672073693706063450815439036727677693426539773230907108536439624764190451690617601990707299020378044399608754531527675609088000000000000000000000 : Int) = (121006318094197354074453823695684245389604151611098235547604612850847128810288255694066672050317247843278656627451948280022374893596331326072834460271234035385899761884477868909 : Int) * 2281083080629644366760225555501659424803454515291890022498033757613650624273692553716522407057159767357670719410426250078967775919282843641493916511639794750586880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082P06LogY) * q11EdgeS004G020082P06LogP6) / ((1 : Rat) - (q11EdgeS004G020082P06LogY ^ 2))))) + ((q11EdgeS004G020082P06LogUp - q11EdgeS004G020082P06LogDown) / q11EdgeS004G020082P06LogDown)) + ((q11EdgeS004G020082P06LogK : Rat) * L2.hi)) = N3.frac (121006318094197354074453823695684245389604151611098235547604612850847128810288255694066672050317247843278656627451948280022374893596331326072834460271234035385899761884477868909) (217541034758533894229910426664510672073693706063450815439036727677693426539773230907108536439624764190451690617601990707299020378044399608754531527675609088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (217541034758533894229910426664510672073693706063450815439036727677693426539773230907108536439624764190451690617601990707299020378044399608754531527675609088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (611598882603 : Int) * 217541034758533894229910426664510672073693706063450815439036727677693426539773230907108536439624764190451690617601990707299020378044399608754531527675609088000000000000000000000 ≤ (121006318093969853273558572425405162757077728393619053976012244425889528326922182665564912078540104941358230921954877738908932719903960739375132284927229361812399708811392103571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61521473166862058742315443309117711744055148050384211662075087363498186899402125948740590283027641756668358758356445679989511903666336856531097233821361311962141969942992388096 rfl
  have hInt115 : (121006318093969853273558572425405162757077728393619053976012244425889528326922182665564912078540104941358230921954877738908932719903960739375132284927229361812399708811392103571 : Int) * 1099511627776 < ((611598882603 : Int)+1) * 217541034758533894229910426664510672073693706063450815439036727677693426539773230907108536439624764190451690617601990707299020378044399608754531527675609088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156019561591671835487594983355392960329638558013066603776961640314195239640371104958367946156597122433783331859245545027309508474378062752223434293854247776037858030057007611903 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082P06LogY) * q11EdgeS004G020082P06LogP6) / ((1 : Rat) - (q11EdgeS004G020082P06LogY ^ 2))))) + ((q11EdgeS004G020082P06LogK : Rat) * L2.lo))) = N3.frac (611598882603) 1099511627776 := root129_rdn_cert (611598882603 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (217541034758533894229910426664510672073693706063450815439036727677693426539773230907108536439624764190451690617601990707299020378044399608754531527675609088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((611598882605 : Int)-1) * 217541034758533894229910426664510672073693706063450815439036727677693426539773230907108536439624764190451690617601990707299020378044399608754531527675609088000000000000000000000 < (121006318094197354074453823695684245389604151611098235547604612850847128810288255694066672050317247843278656627451948280022374893596331326072834460271234035385899761884477868909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94120214321009566765490891737745874851975627160720283487274970934720127620489044091158265444494461440173889999892390843636599577836588499119317109496326355973062911982131216383 rfl
  have hInt119 : (121006318094197354074453823695684245389604151611098235547604612850847128810288255694066672050317247843278656627451948280022374893596331326072834460271234035385899761884477868909 : Int) * 1099511627776 ≤ (611598882605 : Int) * 217541034758533894229910426664510672073693706063450815439036727677693426539773230907108536439624764190451690617601990707299020378044399608754531527675609088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123420820437524327464419534926764797221718078902730531951761756742973298919284186815950270995130302750277800617709599863662420800207811109635214418179282732026937088017868783616 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082P06LogY) * q11EdgeS004G020082P06LogP6) / ((1 : Rat) - (q11EdgeS004G020082P06LogY ^ 2))))) + ((q11EdgeS004G020082P06LogUp - q11EdgeS004G020082P06LogDown) / q11EdgeS004G020082P06LogDown)) + ((q11EdgeS004G020082P06LogK : Rat) * L2.hi))) = N3.frac (611598882605) 1099511627776 := root129_rup_cert (611598882605 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G020082P06LogPositive.lo = N3.frac (611598882603) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G020082P06LogPositive.hi = N3.frac (611598882605) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (611598882603 : Int) * 1099511627776 = (611598882603 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082P06LogY) * q11EdgeS004G020082P06LogP6) / ((1 : Rat) - (q11EdgeS004G020082P06LogY ^ 2))))) + ((q11EdgeS004G020082P06LogK : Rat) * L2.lo))) = q11EdgeS004G020082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (611598882605 : Int) * 1099511627776 = (611598882605 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G020082P06LogY * q11EdgeS004G020082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082P06LogY) * q11EdgeS004G020082P06LogP6) / ((1 : Rat) - (q11EdgeS004G020082P06LogY ^ 2))))) + ((q11EdgeS004G020082P06LogUp - q11EdgeS004G020082P06LogDown) / q11EdgeS004G020082P06LogDown)) + ((q11EdgeS004G020082P06LogK : Rat) * L2.hi))) = q11EdgeS004G020082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G020082P06LogValue : QI := ⟨((611598882603 : Rat) / 1099511627776), ((611598882605 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G020082P06LogValue_exact : logI q11EdgeS004G020082P06LogArgument = q11EdgeS004G020082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G020082P06LogArgument q11EdgeS004G020082P06LogK q11EdgeS004G020082P06LogPositive q11EdgeS004G020082P06LogValue q11EdgeS004G020082P06LogK_exact q11EdgeS004G020082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P06LogArgument = N3.frac (57818475503282443429524461297351409453367521) (33150653393527298359355878426495338025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (33150653393527298359355878426495338025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33150653393527298359355878426495338024999999 rfl
  have hInt7 : (0 : Int) * 33150653393527298359355878426495338025000000 < (57818475503282443429524461297351409453367521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57818475503282443429524461297351409453367520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G020082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082P06LogPositive.lo = N3.frac (611598882603) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G020082P06LogPositive.hi = N3.frac (611598882605) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G020082P06LogValue.lo = N3.frac (611598882603) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G020082P06LogValue.hi = N3.frac (611598882605) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (611598882603 : Int) * 1099511627776 = (611598882603 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G020082P06LogPositive.lo = q11EdgeS004G020082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (611598882605 : Int) * 1099511627776 = (611598882605 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G020082P06LogPositive.hi = q11EdgeS004G020082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G020082P06AtanMagnitude : Rat := ((2053512998917672992763 : Rat) / 1485718485850000000000)
def q11EdgeS004G020082P06AtanReduced : Rat := ((1485718485850000000000 : Rat) / 2053512998917672992763)
def q11EdgeS004G020082P06AtanRatio : Rat := ((-217665053353018978289 : Rat) / 12671207453220691971052)
def q11EdgeS004G020082P06AtanDown : Rat := ((-9443664229 : Rat) / 549755813888)
def q11EdgeS004G020082P06AtanUp : Rat := ((-18887328457 : Rat) / 1099511627776)
def q11EdgeS004G020082P06AtanIndex : Nat := 3
theorem q11EdgeS004G020082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G020082P06AtanArgument = q11EdgeS004G020082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G020082P06AtanArgument = N3.frac (2053512998917672992763) (1485718485850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1485718485850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1485718485849999999999 rfl
  have hInt5 : (0 : Int) * 1485718485850000000000 ≤ (2053512998917672992763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2053512998917672992763 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G020082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G020082P06AtanMagnitude = N3.frac (2053512998917672992763) (1485718485850000000000) := rfl
  have hInt8 : (1485718485850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1485718485850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2053512998917672992763 : Int) * 1485718485850000000000 = (2053512998917672992763 : Int) * 1485718485850000000000 := rfl
  have hBridge11 : q11EdgeS004G020082P06AtanArgument = q11EdgeS004G020082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G020082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G020082P06AtanMagnitude = q11EdgeS004G020082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G020082P06AtanMagnitude = N3.frac (2053512998917672992763) (1485718485850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1485718485850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1485718485849999999999 rfl
  have hInt5 : (1 : Int) * 1485718485850000000000 < (2053512998917672992763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567794513067672992762 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G020082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1485718485850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2053512998917672992763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2053512998917672992763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1485718485850000000000 * (2053512998917672992763 : Int) = (1485718485850000000000 : Int) * 1 * (2053512998917672992763 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G020082P06AtanMagnitude) = N3.frac (1485718485850000000000) (2053512998917672992763) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G020082P06AtanReduced = N3.frac (1485718485850000000000) (2053512998917672992763) := rfl
  have hInt14 : (2053512998917672992763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2053512998917672992763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1485718485850000000000 : Int) * 2053512998917672992763 = (1485718485850000000000 : Int) * 2053512998917672992763 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G020082P06AtanMagnitude) = q11EdgeS004G020082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G020082P06AtanIndex_exact : atIdx q11EdgeS004G020082P06AtanReduced = q11EdgeS004G020082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G020082P06AtanReduced = N3.frac (1485718485850000000000) (2053512998917672992763) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2053512998917672992763 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2053512998917672992762 rfl
  have hInt12 : (1 : Int) * 2053512998917672992763 ≤ (1485718485850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9832234887882327007237 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G020082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (2053512998917672992763 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2053512998917672992762 rfl
  have hInt24 : (3 : Int) * 2053512998917672992763 ≤ (1485718485850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5725208890046981021711 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G020082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (2053512998917672992763 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2053512998917672992762 rfl
  have hInt36 : (5 : Int) * 2053512998917672992763 ≤ (1485718485850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1618182892211635036185 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G020082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G020082P06AtanIndex]
theorem q11EdgeS004G020082P06AtanRatio_exact : (q11EdgeS004G020082P06AtanReduced - (q11EdgeS004G020082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G020082P06AtanReduced * ((q11EdgeS004G020082P06AtanIndex : Rat) / 4)) = q11EdgeS004G020082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G020082P06AtanReduced = N3.frac (1485718485850000000000) (2053512998917672992763) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G020082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G020082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G020082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G020082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2053512998917672992763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8214051995670691971052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1485718485850000000000 : Int) * 4 - (3 : Int) * 2053512998917672992763) * (8214051995670691971052 : Int) = (-217665053353018978289 : Int) * 2053512998917672992763 * 4 := rfl
  have hBridge16 : (q11EdgeS004G020082P06AtanReduced - ((q11EdgeS004G020082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-217665053353018978289) (8214051995670691971052) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2053512998917672992763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2053512998917672992763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1485718485850000000000 : Int) * (3 : Int) * (2053512998917672992763 : Int) = (1114288864387500000000 : Int) * 2053512998917672992763 * 4 := rfl
  have hBridge22 : (q11EdgeS004G020082P06AtanReduced * ((q11EdgeS004G020082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (1114288864387500000000) (2053512998917672992763) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2053512998917672992763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2053512998917672992763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2053512998917672992763 + (1114288864387500000000 : Int) * 1) * (2053512998917672992763 : Int) = (3167801863305172992763 : Int) * 1 * 2053512998917672992763 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G020082P06AtanReduced * ((q11EdgeS004G020082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3167801863305172992763) (2053512998917672992763) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8214051995670691971052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2053512998917672992763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12671207453220691971052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3167801863305172992763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-217665053353018978289 : Int) * 2053512998917672992763 * (12671207453220691971052 : Int) = (-217665053353018978289 : Int) * 8214051995670691971052 * (3167801863305172992763 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G020082P06AtanReduced - ((q11EdgeS004G020082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G020082P06AtanReduced * ((q11EdgeS004G020082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-217665053353018978289) (12671207453220691971052) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G020082P06AtanRatio = N3.frac (-217665053353018978289) (12671207453220691971052) := rfl
  have hInt35 : (12671207453220691971052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12671207453220691971052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-217665053353018978289 : Int) * 12671207453220691971052 = (-217665053353018978289 : Int) * 12671207453220691971052 := rfl
  have hBridge38 : ((q11EdgeS004G020082P06AtanReduced - ((q11EdgeS004G020082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G020082P06AtanReduced * ((q11EdgeS004G020082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G020082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G020082P06AtanDown_exact : rdn q11EdgeS004G020082P06AtanRatio = q11EdgeS004G020082P06AtanDown := by
  have hBridge1 : q11EdgeS004G020082P06AtanRatio = N3.frac (-217665053353018978289) (12671207453220691971052) := rfl
  have hInt2 : 0 < (12671207453220691971052 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-18887328458 : Int) * 12671207453220691971052 ≤ (-217665053353018978289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6309095636943758442552 rfl
  have hInt4 : (-217665053353018978289 : Int) * 1099511627776 < ((-18887328458 : Int)+1) * 12671207453220691971052 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6362111816276933528499 rfl
  have hBridge5 : (rdn q11EdgeS004G020082P06AtanRatio) = N3.frac (-18887328458) 1099511627776 := root129_rdn_cert (-18887328458 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G020082P06AtanDown = N3.frac (-9443664229) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-18887328458 : Int) * 549755813888 = (-9443664229 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G020082P06AtanRatio) = q11EdgeS004G020082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G020082P06AtanUp_exact : rup q11EdgeS004G020082P06AtanRatio = q11EdgeS004G020082P06AtanUp := by
  have hBridge1 : q11EdgeS004G020082P06AtanRatio = N3.frac (-217665053353018978289) (12671207453220691971052) := rfl
  have hInt2 : 0 < (12671207453220691971052 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-18887328457 : Int)-1) * 12671207453220691971052 < (-217665053353018978289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6309095636943758442551 rfl
  have hInt4 : (-217665053353018978289 : Int) * 1099511627776 ≤ (-18887328457 : Int) * 12671207453220691971052 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6362111816276933528500 rfl
  have hBridge5 : (rup q11EdgeS004G020082P06AtanRatio) = N3.frac (-18887328457) 1099511627776 := root129_rup_cert (-18887328457 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G020082P06AtanUp = N3.frac (-18887328457) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-18887328457 : Int) * 1099511627776 = (-18887328457 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G020082P06AtanRatio) = q11EdgeS004G020082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G020082P06AtanH0 : Rat := ((8736929594088145017514474673232967328261464454376394477013558864208222761776593534174909213702927625334374185525979704157 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G020082P06AtanH1 : Rat := ((9635266906072898070204667012496958336144035164417144365074941790490425355778292474157194695307483 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G020082P06AtanH2 : Rat := ((19127609380064183723016044150681085590977039961293251584605222164660431917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G020082P06AtanH3 : Rat := ((9040966435948397877654418581447318504829615649359 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G020082P06AtanH4 : Rat := ((3323743358793599382962015 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G020082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G020082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G020082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G020082P06AtanP1 : Rat := ((89182794070094164441 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G020082P06AtanP2 : Rat := ((7953570758148822860800848196681948842481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G020082P06AtanP3 : Rat := ((709321663045909187152105350105512433588024304655212820418121 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G020082P06AtanP4 : Rat := ((63259287804880040871597209601350110518771117649548153248315448252313175750235361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G020082P06AtanP5 : Rat := ((5641640037323435801579041901984564804386576420805683681993733131638997312457301451246564938386998201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G020082P06AtanP6 : Rat := ((503137221666214330957526855241045644666193830944464287613375416883034660544006926590162589822575020065836879197265170641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G020082P06AtanH6_exact : hsum (-q11EdgeS004G020082P06AtanDown ^ 2) 6 0 = q11EdgeS004G020082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G020082P06AtanDown = N3.frac (-9443664229) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9443664229 : Int) * (-9443664229 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (89182794070094164441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082P06AtanDown * q11EdgeS004G020082P06AtanDown) = N3.frac (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P06AtanDown ^ 2) = (q11EdgeS004G020082P06AtanDown * q11EdgeS004G020082P06AtanDown) := pow_two q11EdgeS004G020082P06AtanDown
  have hBridge8 : (q11EdgeS004G020082P06AtanDown ^ 2) = N3.frac (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P06AtanDown ^ 2)) = N3.frac (-89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G020082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G020082P06AtanH5_exact : hsum (-q11EdgeS004G020082P06AtanDown ^ 2) 5 1 = q11EdgeS004G020082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G020082P06AtanDown = N3.frac (-9443664229) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9443664229 : Int) * (-9443664229 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (89182794070094164441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082P06AtanDown * q11EdgeS004G020082P06AtanDown) = N3.frac (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P06AtanDown ^ 2) = (q11EdgeS004G020082P06AtanDown * q11EdgeS004G020082P06AtanDown) := pow_two q11EdgeS004G020082P06AtanDown
  have hBridge8 : (q11EdgeS004G020082P06AtanDown ^ 2) = N3.frac (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P06AtanDown ^ 2)) = N3.frac (-89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-89182794070094164441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P06AtanDown ^ 2)) * q11EdgeS004G020082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G020082P06AtanDown ^ 2)) * q11EdgeS004G020082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G020082P06AtanDown ^ 2)) * q11EdgeS004G020082P06AtanH6)) = q11EdgeS004G020082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P06AtanDown ^ 2) 5 0 q11EdgeS004G020082P06AtanH6 q11EdgeS004G020082P06AtanH5 q11EdgeS004G020082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e517618f9729af2c : q11EdgeS004G020082P06AtanH4 = N3.frac (3323743358793599382962015) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G020082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P06AtanH4_exact : hsum (-q11EdgeS004G020082P06AtanDown ^ 2) 4 2 = q11EdgeS004G020082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G020082P06AtanDown = N3.frac (-9443664229) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9443664229 : Int) * (-9443664229 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (89182794070094164441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082P06AtanDown * q11EdgeS004G020082P06AtanDown) = N3.frac (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P06AtanDown ^ 2) = (q11EdgeS004G020082P06AtanDown * q11EdgeS004G020082P06AtanDown) := pow_two q11EdgeS004G020082P06AtanDown
  have hBridge8 : (q11EdgeS004G020082P06AtanDown ^ 2) = N3.frac (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P06AtanDown ^ 2)) = N3.frac (-89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P06AtanH4 = N3.frac (3323743358793599382962015) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e517618f9729af2c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-89182794070094164441 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-89182794070094164441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P06AtanDown ^ 2)) * q11EdgeS004G020082P06AtanH5) = N3.frac (-89182794070094164441) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-89182794070094164441 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323743358793599382962015 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G020082P06AtanDown ^ 2)) * q11EdgeS004G020082P06AtanH5)) = N3.frac (3323743358793599382962015) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323743358793599382962015 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323743358793599382962015 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G020082P06AtanDown ^ 2)) * q11EdgeS004G020082P06AtanH5)) = q11EdgeS004G020082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P06AtanDown ^ 2) 4 1 q11EdgeS004G020082P06AtanH5 q11EdgeS004G020082P06AtanH4 q11EdgeS004G020082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7003e1f035a11fea : q11EdgeS004G020082P06AtanH3 = N3.frac (9040966435948397877654418581447318504829615649359) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G020082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P06AtanH3_exact : hsum (-q11EdgeS004G020082P06AtanDown ^ 2) 3 3 = q11EdgeS004G020082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G020082P06AtanDown = N3.frac (-9443664229) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9443664229 : Int) * (-9443664229 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (89182794070094164441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082P06AtanDown * q11EdgeS004G020082P06AtanDown) = N3.frac (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P06AtanDown ^ 2) = (q11EdgeS004G020082P06AtanDown * q11EdgeS004G020082P06AtanDown) := pow_two q11EdgeS004G020082P06AtanDown
  have hBridge8 : (q11EdgeS004G020082P06AtanDown ^ 2) = N3.frac (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P06AtanDown ^ 2)) = N3.frac (-89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P06AtanH3 = N3.frac (9040966435948397877654418581447318504829615649359) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7003e1f035a11fea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P06AtanH4 = N3.frac (3323743358793599382962015) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e517618f9729af2c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-89182794070094164441 : Int) * (3323743358793599382962015 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-296420719509132675840188712097525613066708615 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P06AtanDown ^ 2)) * q11EdgeS004G020082P06AtanH4) = N3.frac (-296420719509132675840188712097525613066708615) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-296420719509132675840188712097525613066708615 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9040966435948397877654418581447318504829615649359 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G020082P06AtanDown ^ 2)) * q11EdgeS004G020082P06AtanH4)) = N3.frac (9040966435948397877654418581447318504829615649359) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9040966435948397877654418581447318504829615649359 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9040966435948397877654418581447318504829615649359 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G020082P06AtanDown ^ 2)) * q11EdgeS004G020082P06AtanH4)) = q11EdgeS004G020082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P06AtanDown ^ 2) 3 2 q11EdgeS004G020082P06AtanH4 q11EdgeS004G020082P06AtanH3 q11EdgeS004G020082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d56166a4d52740e6 : q11EdgeS004G020082P06AtanH2 = N3.frac (19127609380064183723016044150681085590977039961293251584605222164660431917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G020082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P06AtanH2_exact : hsum (-q11EdgeS004G020082P06AtanDown ^ 2) 2 4 = q11EdgeS004G020082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G020082P06AtanDown = N3.frac (-9443664229) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9443664229 : Int) * (-9443664229 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (89182794070094164441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082P06AtanDown * q11EdgeS004G020082P06AtanDown) = N3.frac (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P06AtanDown ^ 2) = (q11EdgeS004G020082P06AtanDown * q11EdgeS004G020082P06AtanDown) := pow_two q11EdgeS004G020082P06AtanDown
  have hBridge8 : (q11EdgeS004G020082P06AtanDown ^ 2) = N3.frac (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P06AtanDown ^ 2)) = N3.frac (-89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P06AtanH2 = N3.frac (19127609380064183723016044150681085590977039961293251584605222164660431917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d56166a4d52740e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P06AtanH3 = N3.frac (9040966435948397877654418581447318504829615649359) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7003e1f035a11fea
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-89182794070094164441 : Int) * (9040966435948397877654418581447318504829615649359 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-806298647851819150619819910165792643486821912611989261058996742243319 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P06AtanDown ^ 2)) * q11EdgeS004G020082P06AtanH3) = N3.frac (-806298647851819150619819910165792643486821912611989261058996742243319) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-806298647851819150619819910165792643486821912611989261058996742243319 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19127609380064183723016044150681085590977039961293251584605222164660431917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G020082P06AtanDown ^ 2)) * q11EdgeS004G020082P06AtanH3)) = N3.frac (19127609380064183723016044150681085590977039961293251584605222164660431917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19127609380064183723016044150681085590977039961293251584605222164660431917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19127609380064183723016044150681085590977039961293251584605222164660431917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G020082P06AtanDown ^ 2)) * q11EdgeS004G020082P06AtanH3)) = q11EdgeS004G020082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P06AtanDown ^ 2) 2 3 q11EdgeS004G020082P06AtanH3 q11EdgeS004G020082P06AtanH2 q11EdgeS004G020082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_713faecbde52ea62 : q11EdgeS004G020082P06AtanH1 = N3.frac (9635266906072898070204667012496958336144035164417144365074941790490425355778292474157194695307483) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G020082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P06AtanH1_exact : hsum (-q11EdgeS004G020082P06AtanDown ^ 2) 1 5 = q11EdgeS004G020082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G020082P06AtanDown = N3.frac (-9443664229) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9443664229 : Int) * (-9443664229 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (89182794070094164441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082P06AtanDown * q11EdgeS004G020082P06AtanDown) = N3.frac (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P06AtanDown ^ 2) = (q11EdgeS004G020082P06AtanDown * q11EdgeS004G020082P06AtanDown) := pow_two q11EdgeS004G020082P06AtanDown
  have hBridge8 : (q11EdgeS004G020082P06AtanDown ^ 2) = N3.frac (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P06AtanDown ^ 2)) = N3.frac (-89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P06AtanH1 = N3.frac (9635266906072898070204667012496958336144035164417144365074941790490425355778292474157194695307483) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_713faecbde52ea62
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P06AtanH2 = N3.frac (19127609380064183723016044150681085590977039961293251584605222164660431917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d56166a4d52740e6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-89182794070094164441 : Int) * (19127609380064183723016044150681085590977039961293251584605222164660431917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-1705853648395465600997325885200618411135629809160124334562338551230047646081882391716282863397 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P06AtanDown ^ 2)) * q11EdgeS004G020082P06AtanH2) = N3.frac (-1705853648395465600997325885200618411135629809160124334562338551230047646081882391716282863397) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-1705853648395465600997325885200618411135629809160124334562338551230047646081882391716282863397 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9635266906072898070204667012496958336144035164417144365074941790490425355778292474157194695307483 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G020082P06AtanDown ^ 2)) * q11EdgeS004G020082P06AtanH2)) = N3.frac (9635266906072898070204667012496958336144035164417144365074941790490425355778292474157194695307483) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9635266906072898070204667012496958336144035164417144365074941790490425355778292474157194695307483 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9635266906072898070204667012496958336144035164417144365074941790490425355778292474157194695307483 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G020082P06AtanDown ^ 2)) * q11EdgeS004G020082P06AtanH2)) = q11EdgeS004G020082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P06AtanDown ^ 2) 1 4 q11EdgeS004G020082P06AtanH2 q11EdgeS004G020082P06AtanH1 q11EdgeS004G020082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_58d1128d9a935771 : q11EdgeS004G020082P06AtanH0 = N3.frac (8736929594088145017514474673232967328261464454376394477013558864208222761776593534174909213702927625334374185525979704157) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G020082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P06AtanH0_exact : hsum (-q11EdgeS004G020082P06AtanDown ^ 2) 0 6 = q11EdgeS004G020082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G020082P06AtanDown = N3.frac (-9443664229) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9443664229 : Int) * (-9443664229 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (89182794070094164441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082P06AtanDown * q11EdgeS004G020082P06AtanDown) = N3.frac (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P06AtanDown ^ 2) = (q11EdgeS004G020082P06AtanDown * q11EdgeS004G020082P06AtanDown) := pow_two q11EdgeS004G020082P06AtanDown
  have hBridge8 : (q11EdgeS004G020082P06AtanDown ^ 2) = N3.frac (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P06AtanDown ^ 2)) = N3.frac (-89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P06AtanH0 = N3.frac (8736929594088145017514474673232967328261464454376394477013558864208222761776593534174909213702927625334374185525979704157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_58d1128d9a935771
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P06AtanH1 = N3.frac (9635266906072898070204667012496958336144035164417144365074941790490425355778292474157194695307483) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_713faecbde52ea62
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-89182794070094164441 : Int) * (9635266906072898070204667012496958336144035164417144365074941790490425355778292474157194695307483 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-859300024294692600525259374880469153018526242022976070654681117308498270627891012318470980351267170903637604459812003 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P06AtanDown ^ 2)) * q11EdgeS004G020082P06AtanH1) = N3.frac (-859300024294692600525259374880469153018526242022976070654681117308498270627891012318470980351267170903637604459812003) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-859300024294692600525259374880469153018526242022976070654681117308498270627891012318470980351267170903637604459812003 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736929594088145017514474673232967328261464454376394477013558864208222761776593534174909213702927625334374185525979704157 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G020082P06AtanDown ^ 2)) * q11EdgeS004G020082P06AtanH1)) = N3.frac (8736929594088145017514474673232967328261464454376394477013558864208222761776593534174909213702927625334374185525979704157) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736929594088145017514474673232967328261464454376394477013558864208222761776593534174909213702927625334374185525979704157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736929594088145017514474673232967328261464454376394477013558864208222761776593534174909213702927625334374185525979704157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G020082P06AtanDown ^ 2)) * q11EdgeS004G020082P06AtanH1)) = q11EdgeS004G020082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P06AtanDown ^ 2) 0 5 q11EdgeS004G020082P06AtanH1 q11EdgeS004G020082P06AtanH0 q11EdgeS004G020082P06AtanH1_exact hBridge33
theorem q11EdgeS004G020082P06AtanP0_exact : (q11EdgeS004G020082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G020082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G020082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G020082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dcf06ba33e15eb7e : q11EdgeS004G020082P06AtanP1 = N3.frac (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G020082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P06AtanP1_exact : (q11EdgeS004G020082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G020082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G020082P06AtanP1 = N3.frac (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dcf06ba33e15eb7e
  have hBridge2 : q11EdgeS004G020082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G020082P06AtanDown = N3.frac (-9443664229) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9443664229 : Int) * (-9443664229 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (89182794070094164441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G020082P06AtanDown * q11EdgeS004G020082P06AtanDown) = N3.frac (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P06AtanDown ^ 2) = (q11EdgeS004G020082P06AtanDown * q11EdgeS004G020082P06AtanDown) := pow_two q11EdgeS004G020082P06AtanDown
  have hBridge10 : (q11EdgeS004G020082P06AtanDown ^ 2) = N3.frac (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (89182794070094164441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (89182794070094164441 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P06AtanP0 * (q11EdgeS004G020082P06AtanDown ^ 2)) = N3.frac (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (89182794070094164441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (89182794070094164441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P06AtanP0 * (q11EdgeS004G020082P06AtanDown ^ 2)) = q11EdgeS004G020082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P06AtanDown ^ 2) 0 q11EdgeS004G020082P06AtanP0 q11EdgeS004G020082P06AtanP1 q11EdgeS004G020082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d52994d93aa31b1b : q11EdgeS004G020082P06AtanP2 = N3.frac (7953570758148822860800848196681948842481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G020082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P06AtanP2_exact : (q11EdgeS004G020082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G020082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G020082P06AtanP2 = N3.frac (7953570758148822860800848196681948842481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d52994d93aa31b1b
  have hBridge2 : q11EdgeS004G020082P06AtanP1 = N3.frac (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dcf06ba33e15eb7e
  have hBridge3 : q11EdgeS004G020082P06AtanDown = N3.frac (-9443664229) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9443664229 : Int) * (-9443664229 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (89182794070094164441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G020082P06AtanDown * q11EdgeS004G020082P06AtanDown) = N3.frac (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P06AtanDown ^ 2) = (q11EdgeS004G020082P06AtanDown * q11EdgeS004G020082P06AtanDown) := pow_two q11EdgeS004G020082P06AtanDown
  have hBridge10 : (q11EdgeS004G020082P06AtanDown ^ 2) = N3.frac (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (89182794070094164441 : Int) * (89182794070094164441 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (7953570758148822860800848196681948842481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P06AtanP1 * (q11EdgeS004G020082P06AtanDown ^ 2)) = N3.frac (7953570758148822860800848196681948842481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7953570758148822860800848196681948842481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (7953570758148822860800848196681948842481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P06AtanP1 * (q11EdgeS004G020082P06AtanDown ^ 2)) = q11EdgeS004G020082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P06AtanDown ^ 2) 1 q11EdgeS004G020082P06AtanP1 q11EdgeS004G020082P06AtanP2 q11EdgeS004G020082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_dfc0c3de941b8824 : q11EdgeS004G020082P06AtanP3 = N3.frac (709321663045909187152105350105512433588024304655212820418121) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G020082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P06AtanP3_exact : (q11EdgeS004G020082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G020082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G020082P06AtanP3 = N3.frac (709321663045909187152105350105512433588024304655212820418121) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dfc0c3de941b8824
  have hBridge2 : q11EdgeS004G020082P06AtanP2 = N3.frac (7953570758148822860800848196681948842481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d52994d93aa31b1b
  have hBridge3 : q11EdgeS004G020082P06AtanDown = N3.frac (-9443664229) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9443664229 : Int) * (-9443664229 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (89182794070094164441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G020082P06AtanDown * q11EdgeS004G020082P06AtanDown) = N3.frac (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P06AtanDown ^ 2) = (q11EdgeS004G020082P06AtanDown * q11EdgeS004G020082P06AtanDown) := pow_two q11EdgeS004G020082P06AtanDown
  have hBridge10 : (q11EdgeS004G020082P06AtanDown ^ 2) = N3.frac (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7953570758148822860800848196681948842481 : Int) * (89182794070094164441 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (709321663045909187152105350105512433588024304655212820418121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P06AtanP2 * (q11EdgeS004G020082P06AtanDown ^ 2)) = N3.frac (709321663045909187152105350105512433588024304655212820418121) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (709321663045909187152105350105512433588024304655212820418121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (709321663045909187152105350105512433588024304655212820418121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P06AtanP2 * (q11EdgeS004G020082P06AtanDown ^ 2)) = q11EdgeS004G020082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P06AtanDown ^ 2) 2 q11EdgeS004G020082P06AtanP2 q11EdgeS004G020082P06AtanP3 q11EdgeS004G020082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8e3af236212b219d : q11EdgeS004G020082P06AtanP4 = N3.frac (63259287804880040871597209601350110518771117649548153248315448252313175750235361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G020082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P06AtanP4_exact : (q11EdgeS004G020082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G020082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G020082P06AtanP4 = N3.frac (63259287804880040871597209601350110518771117649548153248315448252313175750235361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8e3af236212b219d
  have hBridge2 : q11EdgeS004G020082P06AtanP3 = N3.frac (709321663045909187152105350105512433588024304655212820418121) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dfc0c3de941b8824
  have hBridge3 : q11EdgeS004G020082P06AtanDown = N3.frac (-9443664229) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9443664229 : Int) * (-9443664229 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (89182794070094164441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G020082P06AtanDown * q11EdgeS004G020082P06AtanDown) = N3.frac (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P06AtanDown ^ 2) = (q11EdgeS004G020082P06AtanDown * q11EdgeS004G020082P06AtanDown) := pow_two q11EdgeS004G020082P06AtanDown
  have hBridge10 : (q11EdgeS004G020082P06AtanDown ^ 2) = N3.frac (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (709321663045909187152105350105512433588024304655212820418121 : Int) * (89182794070094164441 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (63259287804880040871597209601350110518771117649548153248315448252313175750235361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P06AtanP3 * (q11EdgeS004G020082P06AtanDown ^ 2)) = N3.frac (63259287804880040871597209601350110518771117649548153248315448252313175750235361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63259287804880040871597209601350110518771117649548153248315448252313175750235361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (63259287804880040871597209601350110518771117649548153248315448252313175750235361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P06AtanP3 * (q11EdgeS004G020082P06AtanDown ^ 2)) = q11EdgeS004G020082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P06AtanDown ^ 2) 3 q11EdgeS004G020082P06AtanP3 q11EdgeS004G020082P06AtanP4 q11EdgeS004G020082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_01499345bbb5c85f : q11EdgeS004G020082P06AtanP5 = N3.frac (5641640037323435801579041901984564804386576420805683681993733131638997312457301451246564938386998201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G020082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P06AtanP5_exact : (q11EdgeS004G020082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G020082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G020082P06AtanP5 = N3.frac (5641640037323435801579041901984564804386576420805683681993733131638997312457301451246564938386998201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_01499345bbb5c85f
  have hBridge2 : q11EdgeS004G020082P06AtanP4 = N3.frac (63259287804880040871597209601350110518771117649548153248315448252313175750235361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8e3af236212b219d
  have hBridge3 : q11EdgeS004G020082P06AtanDown = N3.frac (-9443664229) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9443664229 : Int) * (-9443664229 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (89182794070094164441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G020082P06AtanDown * q11EdgeS004G020082P06AtanDown) = N3.frac (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P06AtanDown ^ 2) = (q11EdgeS004G020082P06AtanDown * q11EdgeS004G020082P06AtanDown) := pow_two q11EdgeS004G020082P06AtanDown
  have hBridge10 : (q11EdgeS004G020082P06AtanDown ^ 2) = N3.frac (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63259287804880040871597209601350110518771117649548153248315448252313175750235361 : Int) * (89182794070094164441 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (5641640037323435801579041901984564804386576420805683681993733131638997312457301451246564938386998201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P06AtanP4 * (q11EdgeS004G020082P06AtanDown ^ 2)) = N3.frac (5641640037323435801579041901984564804386576420805683681993733131638997312457301451246564938386998201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5641640037323435801579041901984564804386576420805683681993733131638997312457301451246564938386998201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (5641640037323435801579041901984564804386576420805683681993733131638997312457301451246564938386998201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P06AtanP4 * (q11EdgeS004G020082P06AtanDown ^ 2)) = q11EdgeS004G020082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P06AtanDown ^ 2) 4 q11EdgeS004G020082P06AtanP4 q11EdgeS004G020082P06AtanP5 q11EdgeS004G020082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8f7466314c524af4 : q11EdgeS004G020082P06AtanP6 = N3.frac (503137221666214330957526855241045644666193830944464287613375416883034660544006926590162589822575020065836879197265170641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G020082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P06AtanP6_exact : (q11EdgeS004G020082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G020082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G020082P06AtanP6 = N3.frac (503137221666214330957526855241045644666193830944464287613375416883034660544006926590162589822575020065836879197265170641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8f7466314c524af4
  have hBridge2 : q11EdgeS004G020082P06AtanP5 = N3.frac (5641640037323435801579041901984564804386576420805683681993733131638997312457301451246564938386998201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_01499345bbb5c85f
  have hBridge3 : q11EdgeS004G020082P06AtanDown = N3.frac (-9443664229) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9443664229 : Int) * (-9443664229 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (89182794070094164441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G020082P06AtanDown * q11EdgeS004G020082P06AtanDown) = N3.frac (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P06AtanDown ^ 2) = (q11EdgeS004G020082P06AtanDown * q11EdgeS004G020082P06AtanDown) := pow_two q11EdgeS004G020082P06AtanDown
  have hBridge10 : (q11EdgeS004G020082P06AtanDown ^ 2) = N3.frac (89182794070094164441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5641640037323435801579041901984564804386576420805683681993733131638997312457301451246564938386998201 : Int) * (89182794070094164441 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (503137221666214330957526855241045644666193830944464287613375416883034660544006926590162589822575020065836879197265170641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P06AtanP5 * (q11EdgeS004G020082P06AtanDown ^ 2)) = N3.frac (503137221666214330957526855241045644666193830944464287613375416883034660544006926590162589822575020065836879197265170641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (503137221666214330957526855241045644666193830944464287613375416883034660544006926590162589822575020065836879197265170641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (503137221666214330957526855241045644666193830944464287613375416883034660544006926590162589822575020065836879197265170641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P06AtanP5 * (q11EdgeS004G020082P06AtanDown ^ 2)) = q11EdgeS004G020082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P06AtanDown ^ 2) 5 q11EdgeS004G020082P06AtanP5 q11EdgeS004G020082P06AtanP6 q11EdgeS004G020082P06AtanP5_exact hBridge19
def q11EdgeS004G020082P06AtanSeries : QI := ⟨((-324177140684012563400587994050225913763519003724303360969287537137742658886879713919243689530524570722165248007590779598990928798712013935766509578143865501 : Rat) / (45045 * 2 ^ 507)), ((-324177140666847138174849027613477967795001161297710103608954291838005159065207175924496810688429386508367338471174485352859902962028012899638422053871215971 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G020082P06AtanShifted : QI := ⟨((1127337979938030829776635280279596928808800517522923069310547388881008856563447193832312528355117322186578900729545258177777765583703557216255477415598811848448865466493427 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1127337979939667852295233126412650823320687599723257041807363821008306330572225167010533357674122659002924275113847902850101500081208680525500605285526661970314248566167053 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G020082P06AtanPositive : QI := ⟨((1699978057470060776851857770543574574253706054321167586841047107540597130631962046442665610550961246207851704622218148713647183446590647527124366879831607578451000424573427 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1699978057471697799379455243137363436449598515543327682617380058281420596672128866036651231548375308935129507064920473119788159807287051561382323809885764312260181346833933 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G020082P06AtanValue : QI := ⟨((1038457345595 : Rat) / 1099511627776), ((1038457345597 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_618c53df12e5da65 : q11EdgeS004G020082P06AtanSeries.lo = N3.frac (-324177140684012563400587994050225913763519003724303360969287537137742658886879713919243689530524570722165248007590779598990928798712013935766509578143865501) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G020082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fc8a994422a57ada : q11EdgeS004G020082P06AtanSeries.hi = N3.frac (-324177140666847138174849027613477967795001161297710103608954291838005159065207175924496810688429386508367338471174485352859902962028012899638422053871215971) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G020082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P06AtanSeries_exact : atser q11EdgeS004G020082P06AtanRatio = q11EdgeS004G020082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G020082P06AtanRatio q11EdgeS004G020082P06AtanDown q11EdgeS004G020082P06AtanUp q11EdgeS004G020082P06AtanH0 q11EdgeS004G020082P06AtanP6 q11EdgeS004G020082P06AtanSeries
    q11EdgeS004G020082P06AtanDown_exact q11EdgeS004G020082P06AtanUp_exact q11EdgeS004G020082P06AtanH0_exact q11EdgeS004G020082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P06AtanDown = N3.frac (-9443664229) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G020082P06AtanUp = N3.frac (-18887328457) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G020082P06AtanH0 = N3.frac (8736929594088145017514474673232967328261464454376394477013558864208222761776593534174909213702927625334374185525979704157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_58d1128d9a935771
  have hBridge7 : q11EdgeS004G020082P06AtanP6 = N3.frac (503137221666214330957526855241045644666193830944464287613375416883034660544006926590162589822575020065836879197265170641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8f7466314c524af4
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-9443664229 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9443664228 rfl
  have hBridge11 : q11EdgeS004G020082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-9443664229 : Int) * (8736929594088145017514474673232967328261464454376394477013558864208222761776593534174909213702927625334374185525979704157 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-82508629478981704974866022961336637341428492626949359024566108593909061703053204848160279170768854247946143659952704082327463499953 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G020082P06AtanDown * q11EdgeS004G020082P06AtanH0) = N3.frac (-82508629478981704974866022961336637341428492626949359024566108593909061703053204848160279170768854247946143659952704082327463499953) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G020082P06AtanDown) = N3.frac (9443664229) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-9443664229) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (9443664229 : Int) * (503137221666214330957526855241045644666193830944464287613375416883034660544006926590162589822575020065836879197265170641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (4751458982527672055110763681146723927090379326870710678502401206366277100746595892967747392801451173664700961024207326609992700789 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G020082P06AtanDown) * q11EdgeS004G020082P06AtanP6) = N3.frac (4751458982527672055110763681146723927090379326870710678502401206366277100746595892967747392801451173664700961024207326609992700789) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4751458982527672055110763681146723927090379326870710678502401206366277100746595892967747392801451173664700961024207326609992700789 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (4751458982527672055110763681146723927090379326870710678502401206366277100746595892967747392801451173664700961024207326609992700789 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G020082P06AtanDown) * q11EdgeS004G020082P06AtanP6) / (13 : Rat)) = N3.frac (4751458982527672055110763681146723927090379326870710678502401206366277100746595892967747392801451173664700961024207326609992700789) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-82508629478981704974866022961336637341428492626949359024566108593909061703053204848160279170768854247946143659952704082327463499953 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (4751458982527672055110763681146723927090379326870710678502401206366277100746595892967747392801451173664700961024207326609992700789 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-324177140684012563400587994050225913763519003724303360969287537137742658886879713919243689530524570722165248007590779598990928798712013935766509578143865501 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G020082P06AtanDown * q11EdgeS004G020082P06AtanH0) - (((-q11EdgeS004G020082P06AtanDown) * q11EdgeS004G020082P06AtanP6) / (13 : Rat))) = N3.frac (-324177140684012563400587994050225913763519003724303360969287537137742658886879713919243689530524570722165248007590779598990928798712013935766509578143865501) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-82508629478981704974866022961336637341428492626949359024566108593909061703053204848160279170768854247946143659952704082327463499953 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (4751458982527672055110763681146723927090379326870710678502401206366277100746595892967747392801451173664700961024207326609992700789 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-324177140684012563400555066439476996996177086131993014172472800809007444861877692278883571230216396812626981518158665542357432421052116178993102328727397731 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G020082P06AtanDown * q11EdgeS004G020082P06AtanH0) + (((-q11EdgeS004G020082P06AtanDown) * q11EdgeS004G020082P06AtanP6) / (13 : Rat))) = N3.frac (-324177140684012563400555066439476996996177086131993014172472800809007444861877692278883571230216396812626981518158665542357432421052116178993102328727397731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-18887328457 : Int) * 549755813888 - (-9443664229 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G020082P06AtanUp - q11EdgeS004G020082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-324177140684012563400555066439476996996177086131993014172472800809007444861877692278883571230216396812626981518158665542357432421052116178993102328727397731 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-324177140666847138174849027613477967795001161297710103608954291838005159065207175924496810688429386508367338471174485352859902962028012899638422053871215971 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G020082P06AtanDown * q11EdgeS004G020082P06AtanH0) + (((-q11EdgeS004G020082P06AtanDown) * q11EdgeS004G020082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G020082P06AtanUp - q11EdgeS004G020082P06AtanDown)) = N3.frac (-324177140666847138174849027613477967795001161297710103608954291838005159065207175924496810688429386508367338471174485352859902962028012899638422053871215971) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G020082P06AtanSeries.lo = N3.frac (-324177140684012563400587994050225913763519003724303360969287537137742658886879713919243689530524570722165248007590779598990928798712013935766509578143865501) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_618c53df12e5da65
  have hBridge53 : q11EdgeS004G020082P06AtanSeries.hi = N3.frac (-324177140666847138174849027613477967795001161297710103608954291838005159065207175924496810688429386508367338471174485352859902962028012899638422053871215971) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fc8a994422a57ada
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-324177140684012563400587994050225913763519003724303360969287537137742658886879713919243689530524570722165248007590779598990928798712013935766509578143865501 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-324177140684012563400587994050225913763519003724303360969287537137742658886879713919243689530524570722165248007590779598990928798712013935766509578143865501 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G020082P06AtanDown * q11EdgeS004G020082P06AtanH0) - (((-q11EdgeS004G020082P06AtanDown) * q11EdgeS004G020082P06AtanP6) / (13 : Rat))) = q11EdgeS004G020082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-324177140666847138174849027613477967795001161297710103608954291838005159065207175924496810688429386508367338471174485352859902962028012899638422053871215971 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-324177140666847138174849027613477967795001161297710103608954291838005159065207175924496810688429386508367338471174485352859902962028012899638422053871215971 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G020082P06AtanDown * q11EdgeS004G020082P06AtanH0) + (((-q11EdgeS004G020082P06AtanDown) * q11EdgeS004G020082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G020082P06AtanUp - q11EdgeS004G020082P06AtanDown)) = q11EdgeS004G020082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ab1095f2c50232f4 : q11EdgeS004G020082P06AtanShifted.lo = N3.frac (1127337979938030829776635280279596928808800517522923069310547388881008856563447193832312528355117322186578900729545258177777765583703557216255477415598811848448865466493427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G020082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1954ee1d3fd7346d : q11EdgeS004G020082P06AtanShifted.hi = N3.frac (1127337979939667852295233126412650823320687599723257041807363821008306330572225167010533357674122659002924275113847902850101500081208680525500605285526661970314248566167053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G020082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P06AtanShifted_exact : atanS q11EdgeS004G020082P06AtanReduced = q11EdgeS004G020082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G020082P06AtanReduced q11EdgeS004G020082P06AtanRatio q11EdgeS004G020082P06AtanIndex q11EdgeS004G020082P06AtanSeries q11EdgeS004G020082P06AtanShifted
    q11EdgeS004G020082P06AtanIndex_exact q11EdgeS004G020082P06AtanRatio_exact q11EdgeS004G020082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G020082P06AtanSeries.lo = N3.frac (-324177140684012563400587994050225913763519003724303360969287537137742658886879713919243689530524570722165248007590779598990928798712013935766509578143865501) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_618c53df12e5da65
  have hBridge9 : q11EdgeS004G020082P06AtanSeries.hi = N3.frac (-324177140666847138174849027613477967795001161297710103608954291838005159065207175924496810688429386508367338471174485352859902962028012899638422053871215971) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fc8a994422a57ada
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-324177140684012563400587994050225913763519003724303360969287537137742658886879713919243689530524570722165248007590779598990928798712013935766509578143865501 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1127337979938030829776635280279596928808800517522923069310547388881008856563447193832312528355117322186578900729545258177777765583703557216255477415598811848448865466493427 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G020082P06AtanSeries.lo) = N3.frac (1127337979938030829776635280279596928808800517522923069310547388881008856563447193832312528355117322186578900729545258177777765583703557216255477415598811848448865466493427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-324177140666847138174849027613477967795001161297710103608954291838005159065207175924496810688429386508367338471174485352859902962028012899638422053871215971 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1127337979939667852295233126412650823320687599723257041807363821008306330572225167010533357674122659002924275113847902850101500081208680525500605285526661970314248566167053 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G020082P06AtanSeries.hi) = N3.frac (1127337979939667852295233126412650823320687599723257041807363821008306330572225167010533357674122659002924275113847902850101500081208680525500605285526661970314248566167053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G020082P06AtanShifted.lo = N3.frac (1127337979938030829776635280279596928808800517522923069310547388881008856563447193832312528355117322186578900729545258177777765583703557216255477415598811848448865466493427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ab1095f2c50232f4
  have hBridge21 : q11EdgeS004G020082P06AtanShifted.hi = N3.frac (1127337979939667852295233126412650823320687599723257041807363821008306330572225167010533357674122659002924275113847902850101500081208680525500605285526661970314248566167053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1954ee1d3fd7346d
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1127337979938030829776635280279596928808800517522923069310547388881008856563447193832312528355117322186578900729545258177777765583703557216255477415598811848448865466493427 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1127337979938030829776635280279596928808800517522923069310547388881008856563447193832312528355117322186578900729545258177777765583703557216255477415598811848448865466493427 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G020082P06AtanSeries.lo) = q11EdgeS004G020082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1127337979939667852295233126412650823320687599723257041807363821008306330572225167010533357674122659002924275113847902850101500081208680525500605285526661970314248566167053 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1127337979939667852295233126412650823320687599723257041807363821008306330572225167010533357674122659002924275113847902850101500081208680525500605285526661970314248566167053 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G020082P06AtanSeries.hi) = q11EdgeS004G020082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G020082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5badd79ea65ded6d : q11EdgeS004G020082P06AtanPositive.lo = N3.frac (1699978057470060776851857770543574574253706054321167586841047107540597130631962046442665610550961246207851704622218148713647183446590647527124366879831607578451000424573427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G020082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bcd1a56677f98538 : q11EdgeS004G020082P06AtanPositive.hi = N3.frac (1699978057471697799379455243137363436449598515543327682617380058281420596672128866036651231548375308935129507064920473119788159807287051561382323809885764312260181346833933) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G020082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P06AtanPositive_exact : atanP q11EdgeS004G020082P06AtanMagnitude = q11EdgeS004G020082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G020082P06AtanMagnitude q11EdgeS004G020082P06AtanReduced q11EdgeS004G020082P06AtanShifted q11EdgeS004G020082P06AtanPositive
    q11EdgeS004G020082P06AtanReduced_exact q11EdgeS004G020082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P06AtanMagnitude = N3.frac (2053512998917672992763) (1485718485850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1485718485850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1485718485849999999999 rfl
  have hInt7 : (1 : Int) * 1485718485850000000000 < (2053512998917672992763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567794513067672992762 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G020082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G020082P06AtanShifted.lo = N3.frac (1127337979938030829776635280279596928808800517522923069310547388881008856563447193832312528355117322186578900729545258177777765583703557216255477415598811848448865466493427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ab1095f2c50232f4
  have hBridge24 : q11EdgeS004G020082P06AtanShifted.hi = N3.frac (1127337979939667852295233126412650823320687599723257041807363821008306330572225167010533357674122659002924275113847902850101500081208680525500605285526661970314248566167053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1954ee1d3fd7346d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1127337979939667852295233126412650823320687599723257041807363821008306330572225167010533357674122659002924275113847902850101500081208680525500605285526661970314248566167053 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1699978057470060776851857770543574574253706054321167586841047107540597130631962046442665610550961246207851704622218148713647183446590647527124366879831607578451000424573427 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G020082P06AtanShifted.hi) = N3.frac (1699978057470060776851857770543574574253706054321167586841047107540597130631962046442665610550961246207851704622218148713647183446590647527124366879831607578451000424573427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1127337979938030829776635280279596928808800517522923069310547388881008856563447193832312528355117322186578900729545258177777765583703557216255477415598811848448865466493427 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1699978057471697799379455243137363436449598515543327682617380058281420596672128866036651231548375308935129507064920473119788159807287051561382323809885764312260181346833933 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G020082P06AtanShifted.lo) = N3.frac (1699978057471697799379455243137363436449598515543327682617380058281420596672128866036651231548375308935129507064920473119788159807287051561382323809885764312260181346833933) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G020082P06AtanPositive.lo = N3.frac (1699978057470060776851857770543574574253706054321167586841047107540597130631962046442665610550961246207851704622218148713647183446590647527124366879831607578451000424573427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5badd79ea65ded6d
  have hBridge46 : q11EdgeS004G020082P06AtanPositive.hi = N3.frac (1699978057471697799379455243137363436449598515543327682617380058281420596672128866036651231548375308935129507064920473119788159807287051561382323809885764312260181346833933) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bcd1a56677f98538
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (1699978057470060776851857770543574574253706054321167586841047107540597130631962046442665610550961246207851704622218148713647183446590647527124366879831607578451000424573427 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1699978057470060776851857770543574574253706054321167586841047107540597130631962046442665610550961246207851704622218148713647183446590647527124366879831607578451000424573427 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G020082P06AtanShifted.hi) = q11EdgeS004G020082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1699978057471697799379455243137363436449598515543327682617380058281420596672128866036651231548375308935129507064920473119788159807287051561382323809885764312260181346833933 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1699978057471697799379455243137363436449598515543327682617380058281420596672128866036651231548375308935129507064920473119788159807287051561382323809885764312260181346833933 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G020082P06AtanShifted.lo) = q11EdgeS004G020082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G020082P06AtanValue_exact : atanI q11EdgeS004G020082P06AtanArgument = q11EdgeS004G020082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G020082P06AtanArgument q11EdgeS004G020082P06AtanMagnitude q11EdgeS004G020082P06AtanPositive q11EdgeS004G020082P06AtanValue
    q11EdgeS004G020082P06AtanMagnitude_exact q11EdgeS004G020082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P06AtanArgument = N3.frac (2053512998917672992763) (1485718485850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1485718485850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1485718485849999999999 rfl
  have hInt7 : (0 : Int) * 1485718485850000000000 ≤ (2053512998917672992763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2053512998917672992763 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G020082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082P06AtanPositive.lo = N3.frac (1699978057470060776851857770543574574253706054321167586841047107540597130631962046442665610550961246207851704622218148713647183446590647527124366879831607578451000424573427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5badd79ea65ded6d
  have hBridge10 : q11EdgeS004G020082P06AtanPositive.hi = N3.frac (1699978057471697799379455243137363436449598515543327682617380058281420596672128866036651231548375308935129507064920473119788159807287051561382323809885764312260181346833933) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bcd1a56677f98538
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1038457345595 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1699978057470060776851857770543574574253706054321167586841047107540597130631962046442665610550961246207851704622218148713647183446590647527124366879831607578451000424573427 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 117194355971110758509274380146493315770982409452868943411409460489424666269849126538068023894706562445516338849537557069960886035579707054644818798797097478395831204708352 rfl
  have hInt13 : (1699978057470060776851857770543574574253706054321167586841047107540597130631962046442665610550961246207851704622218148713647183446590647527124366879831607578451000424573427 : Int) * 1099511627776 < ((1038457345595 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1682730936175882778291801424218731340132321313252329462866359822663533669411896055648417587785229384317932033788718587932604925989681615334114745718578902521604168795291647 rfl
  have hBridge14 : (rdn q11EdgeS004G020082P06AtanPositive.lo) = N3.frac (1038457345595) 1099511627776 := root129_rdn_cert (1038457345595 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1038457345597 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1699978057471697799379455243137363436449598515543327682617380058281420596672128866036651231548375308935129507064920473119788159807287051561382323809885764312260181346833933 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 117194367848796195808539276045938479291883956655575622321674417818543140956165506756523208157357136809849646226158860950634782667057877109830900506985146286329696782123007 rfl
  have hInt17 : (1699978057471697799379455243137363436449598515543327682617380058281420596672128866036651231548375308935129507064920473119788159807287051561382323809885764312260181346833933 : Int) * 1099511627776 ≤ (1038457345597 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1682730924298197340992536528319286176611419766049622783956094865334415194725579675429962403522578809953598726412097284051931029358203445278928664010390853713670303217876992 rfl
  have hBridge18 : (rup q11EdgeS004G020082P06AtanPositive.hi) = N3.frac (1038457345597) 1099511627776 := root129_rup_cert (1038457345597 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G020082P06AtanValue.lo = N3.frac (1038457345595) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G020082P06AtanValue.hi = N3.frac (1038457345597) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1038457345595 : Int) * 1099511627776 = (1038457345595 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G020082P06AtanPositive.lo) = q11EdgeS004G020082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1038457345597 : Int) * 1099511627776 = (1038457345597 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G020082P06AtanPositive.hi) = q11EdgeS004G020082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G020082P06 : EV := ⟨⟨((-45353326359 : Rat) / 1099511627776), ((-45353326355 : Rat) / 1099511627776)⟩, ⟨((611598882603 : Rat) / 2199023255552), ((611598882605 : Rat) / 2199023255552)⟩, ⟨((1038457345595 : Rat) / 1099511627776), ((1038457345597 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G020082P06AtU_exact : edge q11EdgeS004G020082P06U q11EdgeS004G020082Y = q11EdgeS004G020082P06 := by
  refine q11Edge082_exact q11EdgeS004G020082P06U q11EdgeS004G020082Y q11EdgeS004G020082P06LogArgument q11EdgeS004G020082P06AtanArgument q11EdgeS004G020082P06LogValue q11EdgeS004G020082P06AtanValue q11EdgeS004G020082P06
    q11EdgeS004G020082P06LogArgument_exact q11EdgeS004G020082P06AtanArgument_exact q11EdgeS004G020082P06LogValue_exact q11EdgeS004G020082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P06U = N3.frac (6160538996753018978289) (5757660409708729805000) := rfl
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
  have hInt18 : (0 : Int) * 5757660409708729805000 ≤ (6160538996753018978289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6160538996753018978289 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G020082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1151532081941745961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1151532081941745960 rfl
  have hInt22 : (0 : Int) * 1151532081941745961 ≤ (891431091510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 891431091510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G020082P06LogValue.lo = N3.frac (611598882603) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G020082P06LogValue.hi = N3.frac (611598882605) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (611598882603 : Int) * (2199023255552 : Int) = (611598882603 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P06LogValue.lo) = N3.frac (611598882603) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (611598882605 : Int) * (2199023255552 : Int) = (611598882605 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P06LogValue.hi) = N3.frac (611598882605) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G020082P06AtanValue.lo = N3.frac (1038457345595) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G020082P06AtanValue.hi = N3.frac (1038457345597) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((611598882603 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1587424372949 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1587424372949) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12661229138520553163865834127360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6160538996753018978289 : Int) * (-1587424372949 : Int) * (12661229138520553163865834127360000 : Int) = (-9779389753948522698633112469904261 : Int) * 5757660409708729805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P06LogValue.lo) - (1 : Rat))) = N3.frac (-9779389753948522698633112469904261) (12661229138520553163865834127360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (891431091510000000 : Int) * (1038457345595 : Int) * (9891585264469182159270182912 : Int) = (7232134102111938596862890625 : Int) * 1151532081941745961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G020082Y * q11EdgeS004G020082P06AtanValue.lo) = N3.frac (7232134102111938596862890625) (9891585264469182159270182912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12661229138520553163865834127360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12661229138520553163865834127360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9779389753948522698633112469904261 : Int) * 9891585264469182159270182912 + (7232134102111938596862890625 : Int) * 12661229138520553163865834127360000) * (12661229138520553163865834127360000 : Int) = (-522258103245241294648612469904261 : Int) * 12661229138520553163865834127360000 * 9891585264469182159270182912 := rfl
  have hBridge57 : ((q11EdgeS004G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P06AtanValue.lo)) = N3.frac (-522258103245241294648612469904261) (12661229138520553163865834127360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((611598882605 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1587424372947 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1587424372947) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12661229138520553163865834127360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6160538996753018978289 : Int) * (-1587424372947 : Int) * (12661229138520553163865834127360000 : Int) = (-9779389753936201620639606431947683 : Int) * 5757660409708729805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P06LogValue.hi) - (1 : Rat))) = N3.frac (-9779389753936201620639606431947683) (12661229138520553163865834127360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (891431091510000000 : Int) * (1038457345597 : Int) * (9891585264469182159270182912 : Int) = (7232134102125867207667734375 : Int) * 1151532081941745961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G020082Y * q11EdgeS004G020082P06AtanValue.hi) = N3.frac (7232134102125867207667734375) (9891585264469182159270182912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12661229138520553163865834127360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12661229138520553163865834127360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9779389753936201620639606431947683 : Int) * 9891585264469182159270182912 + (7232134102125867207667734375 : Int) * 12661229138520553163865834127360000) * (12661229138520553163865834127360000 : Int) = (-522258103215091594824906431947683 : Int) * 12661229138520553163865834127360000 * 9891585264469182159270182912 := rfl
  have hBridge77 : ((q11EdgeS004G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P06AtanValue.hi)) = N3.frac (-522258103215091594824906431947683) (12661229138520553163865834127360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12661229138520553163865834127360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-45353326359 : Int) * 12661229138520553163865834127360000 ≤ (-522258103245241294648612469904261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7021542065027646543672228093886464 rfl
  have hInt80 : (-522258103245241294648612469904261 : Int) * 1099511627776 < ((-45353326359 : Int)+1) * 12661229138520553163865834127360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5639687073492906620193606033473535 rfl
  have hBridge81 : (rdn ((q11EdgeS004G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P06AtanValue.lo))) = N3.frac (-45353326359) 1099511627776 := root129_rdn_cert (-45353326359 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12661229138520553163865834127360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-45353326355 : Int)-1) * 12661229138520553163865834127360000 < (-522258103215091594824906431947683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2187800179586793078631443298516991 rfl
  have hInt84 : (-522258103215091594824906431947683 : Int) * 1099511627776 ≤ (-45353326355 : Int) * 12661229138520553163865834127360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10473428958933760085234390828843008 rfl
  have hBridge85 : (rup ((q11EdgeS004G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P06AtanValue.hi))) = N3.frac (-45353326355) 1099511627776 := root129_rup_cert (-45353326355 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G020082P06.g.lo = N3.frac (-45353326359) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-45353326359 : Int) * 1099511627776 = (-45353326359 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P06AtanValue.lo))) = q11EdgeS004G020082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G020082P06.g.hi = N3.frac (-45353326355) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-45353326355 : Int) * 1099511627776 = (-45353326355 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P06AtanValue.hi))) = q11EdgeS004G020082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G020082P06.l.lo = N3.frac (611598882603) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (611598882603 : Int) * 2199023255552 = (611598882603 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P06LogValue.lo) = q11EdgeS004G020082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G020082P06.l.hi = N3.frac (611598882605) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (611598882605 : Int) * 2199023255552 = (611598882605 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P06LogValue.hi) = q11EdgeS004G020082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G020082P06.a.lo = N3.frac (1038457345595) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1038457345595 : Int) * 1099511627776 = (1038457345595 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G020082P06AtanValue.lo = q11EdgeS004G020082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G020082P06.a.hi = N3.frac (1038457345597) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1038457345597 : Int) * 1099511627776 = (1038457345597 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G020082P06AtanValue.hi = q11EdgeS004G020082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G020082P06_exact : edge (q11EdgeS004G020082X - pinnedEdge 6) q11EdgeS004G020082Y = q11EdgeS004G020082P06 := by
  rw [q11EdgeS004G020082P06U_exact]
  exact q11EdgeS004G020082P06AtU_exact

end Li2Lean.P0.Q11Data
end
