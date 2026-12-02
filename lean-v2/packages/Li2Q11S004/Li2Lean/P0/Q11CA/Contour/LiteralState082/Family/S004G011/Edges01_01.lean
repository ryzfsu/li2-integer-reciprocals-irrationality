/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G011.Coordinates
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
def q11EdgeS004G011082P01U : Rat := ((4938139978447023671767 : Rat) / 2767250612248622102500)
def q11EdgeS004G011082P01LogArgument : Rat := ((27888948785969269332830400365372050552902289 : Rat) / 7657675950990373874661516409851520506250000)
def q11EdgeS004G011082P01AtanArgument : Rat := ((4938139978447023671767 : Rat) / 1871823266025000000000)
theorem q11EdgeS004G011082P01U_exact : q11EdgeS004G011082X - pinnedEdge 1 = q11EdgeS004G011082P01U := by
  have hBridge1 : q11EdgeS004G011082X = N3.frac (11951717916080513920409) (5534501224497244205000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2767250612248622102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11951717916080513920409 : Int) * 32 - (12 : Int) * 5534501224497244205000) * (2767250612248622102500 : Int) = (4938139978447023671767 : Int) * 5534501224497244205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G011082X - pinnedEdge 1) = N3.frac (4938139978447023671767) (2767250612248622102500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G011082P01U = N3.frac (4938139978447023671767) (2767250612248622102500) := rfl
  have hInt9 : (2767250612248622102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2767250612248622102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4938139978447023671767 : Int) * 2767250612248622102500 = (4938139978447023671767 : Int) * 2767250612248622102500 := rfl
  have hBridge12 : (q11EdgeS004G011082X - pinnedEdge 1) = q11EdgeS004G011082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G011082P01LogArgument_exact : q11EdgeS004G011082P01U ^ 2 + q11EdgeS004G011082Y ^ 2 = q11EdgeS004G011082P01LogArgument := by
  have hBridge1 : q11EdgeS004G011082P01U = N3.frac (4938139978447023671767) (2767250612248622102500) := rfl
  have hInt2 : (2767250612248622102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2767250612248622102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7657675950990373874661516409851520506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4938139978447023671767 : Int) * (4938139978447023671767 : Int) * (7657675950990373874661516409851520506250000 : Int) = (24385226446736771413529775365372050552902289 : Int) * 2767250612248622102500 * 2767250612248622102500 := rfl
  have hBridge6 : (q11EdgeS004G011082P01U * q11EdgeS004G011082P01U) = N3.frac (24385226446736771413529775365372050552902289) (7657675950990373874661516409851520506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P01U ^ 2) = (q11EdgeS004G011082P01U * q11EdgeS004G011082P01U) := pow_two q11EdgeS004G011082P01U
  have hBridge8 : (q11EdgeS004G011082P01U ^ 2) = N3.frac (24385226446736771413529775365372050552902289) (7657675950990373874661516409851520506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082Y = N3.frac (748729306410000000) (1106900244899448841) := rfl
  have hInt10 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1225228152158459819945842625576243281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (748729306410000000 : Int) * (748729306410000000 : Int) * (1225228152158459819945842625576243281 : Int) = (560595574277199667088100000000000000 : Int) * 1106900244899448841 * 1106900244899448841 := rfl
  have hBridge14 : (q11EdgeS004G011082Y * q11EdgeS004G011082Y) = N3.frac (560595574277199667088100000000000000) (1225228152158459819945842625576243281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G011082Y ^ 2) = (q11EdgeS004G011082Y * q11EdgeS004G011082Y) := pow_two q11EdgeS004G011082Y
  have hBridge16 : (q11EdgeS004G011082Y ^ 2) = N3.frac (560595574277199667088100000000000000) (1225228152158459819945842625576243281) := hBridge15.trans hBridge14
  have hInt17 : (7657675950990373874661516409851520506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1225228152158459819945842625576243281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7657675950990373874661516409851520506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((24385226446736771413529775365372050552902289 : Int) * 1225228152158459819945842625576243281 + (560595574277199667088100000000000000 : Int) * 7657675950990373874661516409851520506250000) * (7657675950990373874661516409851520506250000 : Int) = (27888948785969269332830400365372050552902289 : Int) * 7657675950990373874661516409851520506250000 * 1225228152158459819945842625576243281 := rfl
  have hBridge21 : ((q11EdgeS004G011082P01U ^ 2) + (q11EdgeS004G011082Y ^ 2)) = N3.frac (27888948785969269332830400365372050552902289) (7657675950990373874661516409851520506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G011082P01LogArgument = N3.frac (27888948785969269332830400365372050552902289) (7657675950990373874661516409851520506250000) := rfl
  have hInt23 : (7657675950990373874661516409851520506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7657675950990373874661516409851520506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27888948785969269332830400365372050552902289 : Int) * 7657675950990373874661516409851520506250000 = (27888948785969269332830400365372050552902289 : Int) * 7657675950990373874661516409851520506250000 := rfl
  have hBridge26 : ((q11EdgeS004G011082P01U ^ 2) + (q11EdgeS004G011082Y ^ 2)) = q11EdgeS004G011082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G011082P01AtanArgument_exact : q11EdgeS004G011082P01U / q11EdgeS004G011082Y = q11EdgeS004G011082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G011082P01U = N3.frac (4938139978447023671767) (2767250612248622102500) := rfl
  have hBridge2 : q11EdgeS004G011082Y = N3.frac (748729306410000000) (1106900244899448841) := rfl
  have hInt3 : (2767250612248622102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1871823266025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (748729306410000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4938139978447023671767 : Int) * 1106900244899448841 * (1871823266025000000000 : Int) = (4938139978447023671767 : Int) * 2767250612248622102500 * (748729306410000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G011082P01U / q11EdgeS004G011082Y) = N3.frac (4938139978447023671767) (1871823266025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G011082P01AtanArgument = N3.frac (4938139978447023671767) (1871823266025000000000) := rfl
  have hInt10 : (1871823266025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1871823266025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4938139978447023671767 : Int) * 1871823266025000000000 = (4938139978447023671767 : Int) * 1871823266025000000000 := rfl
  have hBridge13 : (q11EdgeS004G011082P01U / q11EdgeS004G011082Y) = q11EdgeS004G011082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G011082P01LogK : Int := 2
def q11EdgeS004G011082P01LogDown : Rat := ((500547158055 : Rat) / 549755813888)
def q11EdgeS004G011082P01LogUp : Rat := ((1001094316111 : Rat) / 1099511627776)
def q11EdgeS004G011082P01LogY : Rat := ((-49208655833 : Rat) / 1050302971943)
theorem q11EdgeS004G011082P01LogK_exact : logRed q11EdgeS004G011082P01LogArgument = q11EdgeS004G011082P01LogK := by
  have hBridge1 : q11EdgeS004G011082P01LogArgument = N3.frac (27888948785969269332830400365372050552902289) (7657675950990373874661516409851520506250000) := rfl
  have hInt2 : (7657675950990373874661516409851520506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2414082148463752454822841266826520973595391 : Int) * 27888948785969269332830400365372050552902289 + (8791990394281557035870658407201199534273719 : Int) * 7657675950990373874661516409851520506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G011082P01LogArgument.num = (27888948785969269332830400365372050552902289 : Int) ∧ q11EdgeS004G011082P01LogArgument.den = (7657675950990373874661516409851520506250000 : Nat) := N3.canonical hInt2 (-2414082148463752454822841266826520973595391) (8791990394281557035870658407201199534273719) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 27888948785969269332830400365372050552902289 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (27888948785969269332830400365372050552902289 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 27888948785969269332830400365372050552902289 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 7657675950990373874661516409851520506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7657675950990373874661516409851520506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7657675950990373874661516409851520506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (7657675950990373874661516409851520506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27888948785969269332830400365372050552902289 : Int) * 1 * (30630703803961495498646065639406082025000000 : Int) = (27888948785969269332830400365372050552902289 : Int) * 7657675950990373874661516409851520506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G011082P01LogArgument / pow2z (2 : Int)) = N3.frac (27888948785969269332830400365372050552902289) (30630703803961495498646065639406082025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (30630703803961495498646065639406082025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30630703803961495498646065639406082024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (27888948785969269332830400365372050552902289 : Int) * 3 ≤ (4 : Int) * 30630703803961495498646065639406082025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38855968857938173996093061461508176441293133 rfl
  have hBridge42 : (q11EdgeS004G011082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (30630703803961495498646065639406082025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30630703803961495498646065639406082024999999 rfl
  have hInt45 : (2 : Int) * 30630703803961495498646065639406082025000000 ≤ (27888948785969269332830400365372050552902289 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22405438749984817001199069817303987608706867 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G011082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G011082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G011082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 27888948785969269332830400365372050552902289 : Int) - (Nat.log2 7657675950990373874661516409851520506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G011082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G011082P01LogDown_exact : rdn (q11EdgeS004G011082P01LogArgument / pow2z q11EdgeS004G011082P01LogK) = q11EdgeS004G011082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G011082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G011082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G011082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P01LogArgument = N3.frac (27888948785969269332830400365372050552902289) (7657675950990373874661516409851520506250000) := rfl
  have hInt10 : (7657675950990373874661516409851520506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27888948785969269332830400365372050552902289 : Int) * 1 * (30630703803961495498646065639406082025000000 : Int) = (27888948785969269332830400365372050552902289 : Int) * 7657675950990373874661516409851520506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P01LogArgument / pow2z q11EdgeS004G011082P01LogK) = N3.frac (27888948785969269332830400365372050552902289) (30630703803961495498646065639406082025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (30630703803961495498646065639406082025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1001094316110 : Int) * 30630703803961495498646065639406082025000000 ≤ (27888948785969269332830400365372050552902289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27761509063784510844606895884617656716379264 rfl
  have hInt18 : (27888948785969269332830400365372050552902289 : Int) * 1099511627776 < ((1001094316110 : Int)+1) * 30630703803961495498646065639406082025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2869194740176984654039169754788425308620735 rfl
  have hBridge19 : (rdn (q11EdgeS004G011082P01LogArgument / pow2z q11EdgeS004G011082P01LogK)) = N3.frac (1001094316110) 1099511627776 := root129_rdn_cert (1001094316110 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G011082P01LogDown = N3.frac (500547158055) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1001094316110 : Int) * 549755813888 = (500547158055 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G011082P01LogArgument / pow2z q11EdgeS004G011082P01LogK)) = q11EdgeS004G011082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G011082P01LogUp_exact : rup (q11EdgeS004G011082P01LogArgument / pow2z q11EdgeS004G011082P01LogK) = q11EdgeS004G011082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G011082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G011082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G011082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P01LogArgument = N3.frac (27888948785969269332830400365372050552902289) (7657675950990373874661516409851520506250000) := rfl
  have hInt10 : (7657675950990373874661516409851520506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27888948785969269332830400365372050552902289 : Int) * 1 * (30630703803961495498646065639406082025000000 : Int) = (27888948785969269332830400365372050552902289 : Int) * 7657675950990373874661516409851520506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P01LogArgument / pow2z q11EdgeS004G011082P01LogK) = N3.frac (27888948785969269332830400365372050552902289) (30630703803961495498646065639406082025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (30630703803961495498646065639406082025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1001094316111 : Int)-1) * 30630703803961495498646065639406082025000000 < (27888948785969269332830400365372050552902289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27761509063784510844606895884617656716379263 rfl
  have hInt18 : (27888948785969269332830400365372050552902289 : Int) * 1099511627776 ≤ (1001094316111 : Int) * 30630703803961495498646065639406082025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2869194740176984654039169754788425308620736 rfl
  have hBridge19 : (rup (q11EdgeS004G011082P01LogArgument / pow2z q11EdgeS004G011082P01LogK)) = N3.frac (1001094316111) 1099511627776 := root129_rup_cert (1001094316111 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G011082P01LogUp = N3.frac (1001094316111) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1001094316111 : Int) * 1099511627776 = (1001094316111 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G011082P01LogArgument / pow2z q11EdgeS004G011082P01LogK)) = q11EdgeS004G011082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G011082P01LogY_exact : logCoordinate q11EdgeS004G011082P01LogDown = q11EdgeS004G011082P01LogY := by
  have hBridge1 : q11EdgeS004G011082P01LogDown = N3.frac (500547158055) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((500547158055 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-49208655833 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G011082P01LogDown - (1 : Rat)) = N3.frac (-49208655833) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((500547158055 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1050302971943 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G011082P01LogDown + (1 : Rat)) = N3.frac (1050302971943) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-49208655833 : Int) * 549755813888 * (1050302971943 : Int) = (-49208655833 : Int) * 549755813888 * (1050302971943 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G011082P01LogDown - (1 : Rat)) / (q11EdgeS004G011082P01LogDown + (1 : Rat))) = N3.frac (-49208655833) (1050302971943) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G011082P01LogDown = ((q11EdgeS004G011082P01LogDown - (1 : Rat)) / (q11EdgeS004G011082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G011082P01LogDown = N3.frac (-49208655833) (1050302971943) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G011082P01LogY = N3.frac (-49208655833) (1050302971943) := rfl
  have hInt23 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-49208655833 : Int) * 1050302971943 = (-49208655833 : Int) * 1050302971943 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G011082P01LogDown = q11EdgeS004G011082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G011082P01LogH0 : Rat := ((5664574046685619062728255694228997364813275865893822779955882609656617823009441999128895523616484475742612664161588482901932 : Rat) / 5660426853601967944603593999999666790341764637258565479391751267946173834108170724229992757133746796084506885962415279577785)
def q11EdgeS004G011082P01LogH1 : Rat := ((1712660380854670993835416695845329814242949939533632280237956781085150119645921980241770471856172323 : Rat) / 5131212421282141538417861838815085802519233231119628344617283721864928778540262233198682164511963465)
def q11EdgeS004G011082P01LogH2 : Rat := ((931756373904122224783434827527176616848554060342303012001600551121660380512 : Rat) / 4651476221367593387316231142353247119550082758376103252155433220361720557785)
def q11EdgeS004G011082P01LogH3 : Rat := ((120680121670362605768395995640640145336610370799119 : Rat) / 843318469849738804607313547881224394364093595196693)
def q11EdgeS004G011082P01LogH4 : Rat := ((12156293087875296501462740 : Rat) / 109210496954357526274329651)
def q11EdgeS004G011082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G011082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G011082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G011082P01LogP1 : Rat := ((2421491808890644923889 : Rat) / 1103136332872298245195249)
def q11EdgeS004G011082P01LogP2 : Rat := ((5863622580524487638861242383073242602884321 : Rat) / 1216909768902941997990351439944046745114132172001)
def q11EdgeS004G011082P01LogP3 : Rat := ((14198714049166272847844814946128547367785229613100706328916444369 : Rat) / 1342417379904067355646819954503101621803775687843031241603299630696023249)
def q11EdgeS004G011082P01LogP4 : Rat := ((34382069766836651524590419931800791251409846317113576973743391061631156346868507631041 : Rat) / 1480869385651411699399094325776359538966589677090801831058379140509358954845674526175665848344001)
def q11EdgeS004G011082P01LogP5 : Rat := ((83255900313101637651576929893549985075264275602251396484547861271828493695012541834499029274667527138838449 : Rat) / 1633600823550351499164096392496296331988965263278085275437734853664119432643050714063489973198772524122512809801562851249)
def q11EdgeS004G011082P01LogP6 : Rat := ((201603480649991695642350473354731592324143822135281859624220559312677250730477940016352652873647415253095625473276404345471808161 : Rat) / 1802084421868501101831067569564139489301002520940422407777542732274054062506261523009973648580974360229458962350884917136602055670644103148516001)
theorem q11EdgeS004G011082P01LogH6_exact : hsum (q11EdgeS004G011082P01LogY ^ 2) 6 0 = q11EdgeS004G011082P01LogH6 := by
  have hBridge1 : q11EdgeS004G011082P01LogY = N3.frac (-49208655833) (1050302971943) := rfl
  have hInt2 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49208655833 : Int) * (-49208655833 : Int) * (1103136332872298245195249 : Int) = (2421491808890644923889 : Int) * 1050302971943 * 1050302971943 := rfl
  have hBridge6 : (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogY) = N3.frac (2421491808890644923889) (1103136332872298245195249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P01LogY ^ 2) = (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogY) := pow_two q11EdgeS004G011082P01LogY
  have hBridge8 : (q11EdgeS004G011082P01LogY ^ 2) = N3.frac (2421491808890644923889) (1103136332872298245195249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G011082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G011082P01LogH5_exact : hsum (q11EdgeS004G011082P01LogY ^ 2) 5 1 = q11EdgeS004G011082P01LogH5 := by
  have hBridge1 : q11EdgeS004G011082P01LogY = N3.frac (-49208655833) (1050302971943) := rfl
  have hInt2 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49208655833 : Int) * (-49208655833 : Int) * (1103136332872298245195249 : Int) = (2421491808890644923889 : Int) * 1050302971943 * 1050302971943 := rfl
  have hBridge6 : (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogY) = N3.frac (2421491808890644923889) (1103136332872298245195249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P01LogY ^ 2) = (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogY) := pow_two q11EdgeS004G011082P01LogY
  have hBridge8 : (q11EdgeS004G011082P01LogY ^ 2) = N3.frac (2421491808890644923889) (1103136332872298245195249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2421491808890644923889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1103136332872298245195249 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G011082P01LogY ^ 2) * q11EdgeS004G011082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G011082P01LogY ^ 2) * q11EdgeS004G011082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G011082P01LogY ^ 2) * q11EdgeS004G011082P01LogH6)) = q11EdgeS004G011082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P01LogY ^ 2) 5 0 q11EdgeS004G011082P01LogH6 q11EdgeS004G011082P01LogH5 q11EdgeS004G011082P01LogH6_exact hBridge32
theorem q11EdgeS004G011082P01LogH4_exact : hsum (q11EdgeS004G011082P01LogY ^ 2) 4 2 = q11EdgeS004G011082P01LogH4 := by
  have hBridge1 : q11EdgeS004G011082P01LogY = N3.frac (-49208655833) (1050302971943) := rfl
  have hInt2 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49208655833 : Int) * (-49208655833 : Int) * (1103136332872298245195249 : Int) = (2421491808890644923889 : Int) * 1050302971943 * 1050302971943 := rfl
  have hBridge6 : (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogY) = N3.frac (2421491808890644923889) (1103136332872298245195249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P01LogY ^ 2) = (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogY) := pow_two q11EdgeS004G011082P01LogY
  have hBridge8 : (q11EdgeS004G011082P01LogY ^ 2) = N3.frac (2421491808890644923889) (1103136332872298245195249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P01LogH4 = N3.frac (12156293087875296501462740) (109210496954357526274329651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12134499661595280697147739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2421491808890644923889 : Int) * (1 : Int) * (12134499661595280697147739 : Int) = (2421491808890644923889 : Int) * 1103136332872298245195249 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G011082P01LogY ^ 2) * q11EdgeS004G011082P01LogH5) = N3.frac (2421491808890644923889) (12134499661595280697147739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12134499661595280697147739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (109210496954357526274329651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12134499661595280697147739 + (2421491808890644923889 : Int) * 9) * (109210496954357526274329651 : Int) = (12156293087875296501462740 : Int) * 9 * 12134499661595280697147739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G011082P01LogY ^ 2) * q11EdgeS004G011082P01LogH5)) = N3.frac (12156293087875296501462740) (109210496954357526274329651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109210496954357526274329651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109210496954357526274329651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12156293087875296501462740 : Int) * 109210496954357526274329651 = (12156293087875296501462740 : Int) * 109210496954357526274329651 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G011082P01LogY ^ 2) * q11EdgeS004G011082P01LogH5)) = q11EdgeS004G011082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P01LogY ^ 2) 4 1 q11EdgeS004G011082P01LogH5 q11EdgeS004G011082P01LogH4 q11EdgeS004G011082P01LogH5_exact hBridge32
theorem q11EdgeS004G011082P01LogH3_exact : hsum (q11EdgeS004G011082P01LogY ^ 2) 3 3 = q11EdgeS004G011082P01LogH3 := by
  have hBridge1 : q11EdgeS004G011082P01LogY = N3.frac (-49208655833) (1050302971943) := rfl
  have hInt2 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49208655833 : Int) * (-49208655833 : Int) * (1103136332872298245195249 : Int) = (2421491808890644923889 : Int) * 1050302971943 * 1050302971943 := rfl
  have hBridge6 : (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogY) = N3.frac (2421491808890644923889) (1103136332872298245195249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P01LogY ^ 2) = (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogY) := pow_two q11EdgeS004G011082P01LogY
  have hBridge8 : (q11EdgeS004G011082P01LogY ^ 2) = N3.frac (2421491808890644923889) (1103136332872298245195249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P01LogH3 = N3.frac (120680121670362605768395995640640145336610370799119) (843318469849738804607313547881224394364093595196693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P01LogH4 = N3.frac (12156293087875296501462740) (109210496954357526274329651) := rfl
  have hInt19 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (109210496954357526274329651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (120474067121391257801044792554460627766299085028099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2421491808890644923889 : Int) * (12156293087875296501462740 : Int) * (120474067121391257801044792554460627766299085028099 : Int) = (29436364138763995335886155168502510044469395860 : Int) * 1103136332872298245195249 * 109210496954357526274329651 := rfl
  have hBridge23 : ((q11EdgeS004G011082P01LogY ^ 2) * q11EdgeS004G011082P01LogH4) = N3.frac (29436364138763995335886155168502510044469395860) (120474067121391257801044792554460627766299085028099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (120474067121391257801044792554460627766299085028099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (843318469849738804607313547881224394364093595196693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 120474067121391257801044792554460627766299085028099 + (29436364138763995335886155168502510044469395860 : Int) * 7) * (843318469849738804607313547881224394364093595196693 : Int) = (120680121670362605768395995640640145336610370799119 : Int) * 7 * 120474067121391257801044792554460627766299085028099 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G011082P01LogY ^ 2) * q11EdgeS004G011082P01LogH4)) = N3.frac (120680121670362605768395995640640145336610370799119) (843318469849738804607313547881224394364093595196693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (843318469849738804607313547881224394364093595196693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (843318469849738804607313547881224394364093595196693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (120680121670362605768395995640640145336610370799119 : Int) * 843318469849738804607313547881224394364093595196693 = (120680121670362605768395995640640145336610370799119 : Int) * 843318469849738804607313547881224394364093595196693 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G011082P01LogY ^ 2) * q11EdgeS004G011082P01LogH4)) = q11EdgeS004G011082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P01LogY ^ 2) 3 2 q11EdgeS004G011082P01LogH4 q11EdgeS004G011082P01LogH3 q11EdgeS004G011082P01LogH4_exact hBridge32
theorem q11EdgeS004G011082P01LogH2_exact : hsum (q11EdgeS004G011082P01LogY ^ 2) 2 4 = q11EdgeS004G011082P01LogH2 := by
  have hBridge1 : q11EdgeS004G011082P01LogY = N3.frac (-49208655833) (1050302971943) := rfl
  have hInt2 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49208655833 : Int) * (-49208655833 : Int) * (1103136332872298245195249 : Int) = (2421491808890644923889 : Int) * 1050302971943 * 1050302971943 := rfl
  have hBridge6 : (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogY) = N3.frac (2421491808890644923889) (1103136332872298245195249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P01LogY ^ 2) = (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogY) := pow_two q11EdgeS004G011082P01LogY
  have hBridge8 : (q11EdgeS004G011082P01LogY ^ 2) = N3.frac (2421491808890644923889) (1103136332872298245195249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P01LogH2 = N3.frac (931756373904122224783434827527176616848554060342303012001600551121660380512) (4651476221367593387316231142353247119550082758376103252155433220361720557785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P01LogH3 = N3.frac (120680121670362605768395995640640145336610370799119) (843318469849738804607313547881224394364093595196693) := rfl
  have hInt19 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (843318469849738804607313547881224394364093595196693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (930295244273518677463246228470649423910016551675220650431086644072344111557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2421491808890644923889 : Int) * (120680121670362605768395995640640145336610370799119 : Int) * (930295244273518677463246228470649423910016551675220650431086644072344111557 : Int) = (292225926120709464037719811305438587707501733416472314102781409863253791 : Int) * 1103136332872298245195249 * 843318469849738804607313547881224394364093595196693 := rfl
  have hBridge23 : ((q11EdgeS004G011082P01LogY ^ 2) * q11EdgeS004G011082P01LogH3) = N3.frac (292225926120709464037719811305438587707501733416472314102781409863253791) (930295244273518677463246228470649423910016551675220650431086644072344111557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (930295244273518677463246228470649423910016551675220650431086644072344111557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4651476221367593387316231142353247119550082758376103252155433220361720557785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 930295244273518677463246228470649423910016551675220650431086644072344111557 + (292225926120709464037719811305438587707501733416472314102781409863253791 : Int) * 5) * (4651476221367593387316231142353247119550082758376103252155433220361720557785 : Int) = (931756373904122224783434827527176616848554060342303012001600551121660380512 : Int) * 5 * 930295244273518677463246228470649423910016551675220650431086644072344111557 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G011082P01LogY ^ 2) * q11EdgeS004G011082P01LogH3)) = N3.frac (931756373904122224783434827527176616848554060342303012001600551121660380512) (4651476221367593387316231142353247119550082758376103252155433220361720557785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4651476221367593387316231142353247119550082758376103252155433220361720557785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4651476221367593387316231142353247119550082758376103252155433220361720557785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (931756373904122224783434827527176616848554060342303012001600551121660380512 : Int) * 4651476221367593387316231142353247119550082758376103252155433220361720557785 = (931756373904122224783434827527176616848554060342303012001600551121660380512 : Int) * 4651476221367593387316231142353247119550082758376103252155433220361720557785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G011082P01LogY ^ 2) * q11EdgeS004G011082P01LogH3)) = q11EdgeS004G011082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P01LogY ^ 2) 2 3 q11EdgeS004G011082P01LogH3 q11EdgeS004G011082P01LogH2 q11EdgeS004G011082P01LogH3_exact hBridge32
theorem q11EdgeS004G011082P01LogH1_exact : hsum (q11EdgeS004G011082P01LogY ^ 2) 1 5 = q11EdgeS004G011082P01LogH1 := by
  have hBridge1 : q11EdgeS004G011082P01LogY = N3.frac (-49208655833) (1050302971943) := rfl
  have hInt2 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49208655833 : Int) * (-49208655833 : Int) * (1103136332872298245195249 : Int) = (2421491808890644923889 : Int) * 1050302971943 * 1050302971943 := rfl
  have hBridge6 : (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogY) = N3.frac (2421491808890644923889) (1103136332872298245195249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P01LogY ^ 2) = (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogY) := pow_two q11EdgeS004G011082P01LogY
  have hBridge8 : (q11EdgeS004G011082P01LogY ^ 2) = N3.frac (2421491808890644923889) (1103136332872298245195249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P01LogH1 = N3.frac (1712660380854670993835416695845329814242949939533632280237956781085150119645921980241770471856172323) (5131212421282141538417861838815085802519233231119628344617283721864928778540262233198682164511963465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P01LogH2 = N3.frac (931756373904122224783434827527176616848554060342303012001600551121660380512) (4651476221367593387316231142353247119550082758376103252155433220361720557785) := rfl
  have hInt19 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4651476221367593387316231142353247119550082758376103252155433220361720557785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5131212421282141538417861838815085802519233231119628344617283721864928778540262233198682164511963465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2421491808890644923889 : Int) * (931756373904122224783434827527176616848554060342303012001600551121660380512 : Int) * (5131212421282141538417861838815085802519233231119628344617283721864928778540262233198682164511963465 : Int) = (2256240427290481029462749573634546736538862493756165365528873796840526799167902508876417018851168 : Int) * 1103136332872298245195249 * 4651476221367593387316231142353247119550082758376103252155433220361720557785 := rfl
  have hBridge23 : ((q11EdgeS004G011082P01LogY ^ 2) * q11EdgeS004G011082P01LogH2) = N3.frac (2256240427290481029462749573634546736538862493756165365528873796840526799167902508876417018851168) (5131212421282141538417861838815085802519233231119628344617283721864928778540262233198682164511963465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5131212421282141538417861838815085802519233231119628344617283721864928778540262233198682164511963465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5131212421282141538417861838815085802519233231119628344617283721864928778540262233198682164511963465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5131212421282141538417861838815085802519233231119628344617283721864928778540262233198682164511963465 + (2256240427290481029462749573634546736538862493756165365528873796840526799167902508876417018851168 : Int) * 3) * (5131212421282141538417861838815085802519233231119628344617283721864928778540262233198682164511963465 : Int) = (1712660380854670993835416695845329814242949939533632280237956781085150119645921980241770471856172323 : Int) * 3 * 5131212421282141538417861838815085802519233231119628344617283721864928778540262233198682164511963465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G011082P01LogY ^ 2) * q11EdgeS004G011082P01LogH2)) = N3.frac (1712660380854670993835416695845329814242949939533632280237956781085150119645921980241770471856172323) (5131212421282141538417861838815085802519233231119628344617283721864928778540262233198682164511963465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5131212421282141538417861838815085802519233231119628344617283721864928778540262233198682164511963465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5131212421282141538417861838815085802519233231119628344617283721864928778540262233198682164511963465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1712660380854670993835416695845329814242949939533632280237956781085150119645921980241770471856172323 : Int) * 5131212421282141538417861838815085802519233231119628344617283721864928778540262233198682164511963465 = (1712660380854670993835416695845329814242949939533632280237956781085150119645921980241770471856172323 : Int) * 5131212421282141538417861838815085802519233231119628344617283721864928778540262233198682164511963465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G011082P01LogY ^ 2) * q11EdgeS004G011082P01LogH2)) = q11EdgeS004G011082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P01LogY ^ 2) 1 4 q11EdgeS004G011082P01LogH2 q11EdgeS004G011082P01LogH1 q11EdgeS004G011082P01LogH2_exact hBridge32
theorem q11EdgeS004G011082P01LogH0_exact : hsum (q11EdgeS004G011082P01LogY ^ 2) 0 6 = q11EdgeS004G011082P01LogH0 := by
  have hBridge1 : q11EdgeS004G011082P01LogY = N3.frac (-49208655833) (1050302971943) := rfl
  have hInt2 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49208655833 : Int) * (-49208655833 : Int) * (1103136332872298245195249 : Int) = (2421491808890644923889 : Int) * 1050302971943 * 1050302971943 := rfl
  have hBridge6 : (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogY) = N3.frac (2421491808890644923889) (1103136332872298245195249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P01LogY ^ 2) = (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogY) := pow_two q11EdgeS004G011082P01LogY
  have hBridge8 : (q11EdgeS004G011082P01LogY ^ 2) = N3.frac (2421491808890644923889) (1103136332872298245195249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P01LogH0 = N3.frac (5664574046685619062728255694228997364813275865893822779955882609656617823009441999128895523616484475742612664161588482901932) (5660426853601967944603593999999666790341764637258565479391751267946173834108170724229992757133746796084506885962415279577785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P01LogH1 = N3.frac (1712660380854670993835416695845329814242949939533632280237956781085150119645921980241770471856172323) (5131212421282141538417861838815085802519233231119628344617283721864928778540262233198682164511963465) := rfl
  have hInt19 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5131212421282141538417861838815085802519233231119628344617283721864928778540262233198682164511963465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5660426853601967944603593999999666790341764637258565479391751267946173834108170724229992757133746796084506885962415279577785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2421491808890644923889 : Int) * (1712660380854670993835416695845329814242949939533632280237956781085150119645921980241770471856172323 : Int) * (5660426853601967944603593999999666790341764637258565479391751267946173834108170724229992757133746796084506885962415279577785 : Int) = (4147193083651118124661694229330574471511228635257300564131341710443988901271274898902766482737679658105778199173203324147 : Int) * 1103136332872298245195249 * 5131212421282141538417861838815085802519233231119628344617283721864928778540262233198682164511963465 := rfl
  have hBridge23 : ((q11EdgeS004G011082P01LogY ^ 2) * q11EdgeS004G011082P01LogH1) = N3.frac (4147193083651118124661694229330574471511228635257300564131341710443988901271274898902766482737679658105778199173203324147) (5660426853601967944603593999999666790341764637258565479391751267946173834108170724229992757133746796084506885962415279577785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5660426853601967944603593999999666790341764637258565479391751267946173834108170724229992757133746796084506885962415279577785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5660426853601967944603593999999666790341764637258565479391751267946173834108170724229992757133746796084506885962415279577785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5660426853601967944603593999999666790341764637258565479391751267946173834108170724229992757133746796084506885962415279577785 + (4147193083651118124661694229330574471511228635257300564131341710443988901271274898902766482737679658105778199173203324147 : Int) * 1) * (5660426853601967944603593999999666790341764637258565479391751267946173834108170724229992757133746796084506885962415279577785 : Int) = (5664574046685619062728255694228997364813275865893822779955882609656617823009441999128895523616484475742612664161588482901932 : Int) * 1 * 5660426853601967944603593999999666790341764637258565479391751267946173834108170724229992757133746796084506885962415279577785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G011082P01LogY ^ 2) * q11EdgeS004G011082P01LogH1)) = N3.frac (5664574046685619062728255694228997364813275865893822779955882609656617823009441999128895523616484475742612664161588482901932) (5660426853601967944603593999999666790341764637258565479391751267946173834108170724229992757133746796084506885962415279577785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5660426853601967944603593999999666790341764637258565479391751267946173834108170724229992757133746796084506885962415279577785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5660426853601967944603593999999666790341764637258565479391751267946173834108170724229992757133746796084506885962415279577785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5664574046685619062728255694228997364813275865893822779955882609656617823009441999128895523616484475742612664161588482901932 : Int) * 5660426853601967944603593999999666790341764637258565479391751267946173834108170724229992757133746796084506885962415279577785 = (5664574046685619062728255694228997364813275865893822779955882609656617823009441999128895523616484475742612664161588482901932 : Int) * 5660426853601967944603593999999666790341764637258565479391751267946173834108170724229992757133746796084506885962415279577785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G011082P01LogY ^ 2) * q11EdgeS004G011082P01LogH1)) = q11EdgeS004G011082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P01LogY ^ 2) 0 5 q11EdgeS004G011082P01LogH1 q11EdgeS004G011082P01LogH0 q11EdgeS004G011082P01LogH1_exact hBridge32
theorem q11EdgeS004G011082P01LogP0_exact : (q11EdgeS004G011082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G011082P01LogP0 := by
  have hBridge1 : q11EdgeS004G011082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G011082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G011082P01LogP1_exact : (q11EdgeS004G011082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G011082P01LogP1 := by
  have hBridge1 : q11EdgeS004G011082P01LogP1 = N3.frac (2421491808890644923889) (1103136332872298245195249) := rfl
  have hBridge2 : q11EdgeS004G011082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G011082P01LogY = N3.frac (-49208655833) (1050302971943) := rfl
  have hInt4 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49208655833 : Int) * (-49208655833 : Int) * (1103136332872298245195249 : Int) = (2421491808890644923889 : Int) * 1050302971943 * 1050302971943 := rfl
  have hBridge8 : (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogY) = N3.frac (2421491808890644923889) (1103136332872298245195249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P01LogY ^ 2) = (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogY) := pow_two q11EdgeS004G011082P01LogY
  have hBridge10 : (q11EdgeS004G011082P01LogY ^ 2) = N3.frac (2421491808890644923889) (1103136332872298245195249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2421491808890644923889 : Int) * (1103136332872298245195249 : Int) = (2421491808890644923889 : Int) * 1 * 1103136332872298245195249 := rfl
  have hBridge15 : (q11EdgeS004G011082P01LogP0 * (q11EdgeS004G011082P01LogY ^ 2)) = N3.frac (2421491808890644923889) (1103136332872298245195249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2421491808890644923889 : Int) * 1103136332872298245195249 = (2421491808890644923889 : Int) * 1103136332872298245195249 := rfl
  have hBridge19 : (q11EdgeS004G011082P01LogP0 * (q11EdgeS004G011082P01LogY ^ 2)) = q11EdgeS004G011082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P01LogY ^ 2) 0 q11EdgeS004G011082P01LogP0 q11EdgeS004G011082P01LogP1 q11EdgeS004G011082P01LogP0_exact hBridge19
theorem q11EdgeS004G011082P01LogP2_exact : (q11EdgeS004G011082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G011082P01LogP2 := by
  have hBridge1 : q11EdgeS004G011082P01LogP2 = N3.frac (5863622580524487638861242383073242602884321) (1216909768902941997990351439944046745114132172001) := rfl
  have hBridge2 : q11EdgeS004G011082P01LogP1 = N3.frac (2421491808890644923889) (1103136332872298245195249) := rfl
  have hBridge3 : q11EdgeS004G011082P01LogY = N3.frac (-49208655833) (1050302971943) := rfl
  have hInt4 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49208655833 : Int) * (-49208655833 : Int) * (1103136332872298245195249 : Int) = (2421491808890644923889 : Int) * 1050302971943 * 1050302971943 := rfl
  have hBridge8 : (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogY) = N3.frac (2421491808890644923889) (1103136332872298245195249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P01LogY ^ 2) = (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogY) := pow_two q11EdgeS004G011082P01LogY
  have hBridge10 : (q11EdgeS004G011082P01LogY ^ 2) = N3.frac (2421491808890644923889) (1103136332872298245195249) := hBridge9.trans hBridge8
  have hInt11 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1216909768902941997990351439944046745114132172001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2421491808890644923889 : Int) * (2421491808890644923889 : Int) * (1216909768902941997990351439944046745114132172001 : Int) = (5863622580524487638861242383073242602884321 : Int) * 1103136332872298245195249 * 1103136332872298245195249 := rfl
  have hBridge15 : (q11EdgeS004G011082P01LogP1 * (q11EdgeS004G011082P01LogY ^ 2)) = N3.frac (5863622580524487638861242383073242602884321) (1216909768902941997990351439944046745114132172001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1216909768902941997990351439944046745114132172001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1216909768902941997990351439944046745114132172001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5863622580524487638861242383073242602884321 : Int) * 1216909768902941997990351439944046745114132172001 = (5863622580524487638861242383073242602884321 : Int) * 1216909768902941997990351439944046745114132172001 := rfl
  have hBridge19 : (q11EdgeS004G011082P01LogP1 * (q11EdgeS004G011082P01LogY ^ 2)) = q11EdgeS004G011082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P01LogY ^ 2) 1 q11EdgeS004G011082P01LogP1 q11EdgeS004G011082P01LogP2 q11EdgeS004G011082P01LogP1_exact hBridge19
theorem q11EdgeS004G011082P01LogP3_exact : (q11EdgeS004G011082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G011082P01LogP3 := by
  have hBridge1 : q11EdgeS004G011082P01LogP3 = N3.frac (14198714049166272847844814946128547367785229613100706328916444369) (1342417379904067355646819954503101621803775687843031241603299630696023249) := rfl
  have hBridge2 : q11EdgeS004G011082P01LogP2 = N3.frac (5863622580524487638861242383073242602884321) (1216909768902941997990351439944046745114132172001) := rfl
  have hBridge3 : q11EdgeS004G011082P01LogY = N3.frac (-49208655833) (1050302971943) := rfl
  have hInt4 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49208655833 : Int) * (-49208655833 : Int) * (1103136332872298245195249 : Int) = (2421491808890644923889 : Int) * 1050302971943 * 1050302971943 := rfl
  have hBridge8 : (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogY) = N3.frac (2421491808890644923889) (1103136332872298245195249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P01LogY ^ 2) = (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogY) := pow_two q11EdgeS004G011082P01LogY
  have hBridge10 : (q11EdgeS004G011082P01LogY ^ 2) = N3.frac (2421491808890644923889) (1103136332872298245195249) := hBridge9.trans hBridge8
  have hInt11 : (1216909768902941997990351439944046745114132172001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1342417379904067355646819954503101621803775687843031241603299630696023249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5863622580524487638861242383073242602884321 : Int) * (2421491808890644923889 : Int) * (1342417379904067355646819954503101621803775687843031241603299630696023249 : Int) = (14198714049166272847844814946128547367785229613100706328916444369 : Int) * 1216909768902941997990351439944046745114132172001 * 1103136332872298245195249 := rfl
  have hBridge15 : (q11EdgeS004G011082P01LogP2 * (q11EdgeS004G011082P01LogY ^ 2)) = N3.frac (14198714049166272847844814946128547367785229613100706328916444369) (1342417379904067355646819954503101621803775687843031241603299630696023249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1342417379904067355646819954503101621803775687843031241603299630696023249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1342417379904067355646819954503101621803775687843031241603299630696023249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14198714049166272847844814946128547367785229613100706328916444369 : Int) * 1342417379904067355646819954503101621803775687843031241603299630696023249 = (14198714049166272847844814946128547367785229613100706328916444369 : Int) * 1342417379904067355646819954503101621803775687843031241603299630696023249 := rfl
  have hBridge19 : (q11EdgeS004G011082P01LogP2 * (q11EdgeS004G011082P01LogY ^ 2)) = q11EdgeS004G011082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P01LogY ^ 2) 2 q11EdgeS004G011082P01LogP2 q11EdgeS004G011082P01LogP3 q11EdgeS004G011082P01LogP2_exact hBridge19
theorem q11EdgeS004G011082P01LogP4_exact : (q11EdgeS004G011082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G011082P01LogP4 := by
  have hBridge1 : q11EdgeS004G011082P01LogP4 = N3.frac (34382069766836651524590419931800791251409846317113576973743391061631156346868507631041) (1480869385651411699399094325776359538966589677090801831058379140509358954845674526175665848344001) := rfl
  have hBridge2 : q11EdgeS004G011082P01LogP3 = N3.frac (14198714049166272847844814946128547367785229613100706328916444369) (1342417379904067355646819954503101621803775687843031241603299630696023249) := rfl
  have hBridge3 : q11EdgeS004G011082P01LogY = N3.frac (-49208655833) (1050302971943) := rfl
  have hInt4 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49208655833 : Int) * (-49208655833 : Int) * (1103136332872298245195249 : Int) = (2421491808890644923889 : Int) * 1050302971943 * 1050302971943 := rfl
  have hBridge8 : (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogY) = N3.frac (2421491808890644923889) (1103136332872298245195249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P01LogY ^ 2) = (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogY) := pow_two q11EdgeS004G011082P01LogY
  have hBridge10 : (q11EdgeS004G011082P01LogY ^ 2) = N3.frac (2421491808890644923889) (1103136332872298245195249) := hBridge9.trans hBridge8
  have hInt11 : (1342417379904067355646819954503101621803775687843031241603299630696023249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1480869385651411699399094325776359538966589677090801831058379140509358954845674526175665848344001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14198714049166272847844814946128547367785229613100706328916444369 : Int) * (2421491808890644923889 : Int) * (1480869385651411699399094325776359538966589677090801831058379140509358954845674526175665848344001 : Int) = (34382069766836651524590419931800791251409846317113576973743391061631156346868507631041 : Int) * 1342417379904067355646819954503101621803775687843031241603299630696023249 * 1103136332872298245195249 := rfl
  have hBridge15 : (q11EdgeS004G011082P01LogP3 * (q11EdgeS004G011082P01LogY ^ 2)) = N3.frac (34382069766836651524590419931800791251409846317113576973743391061631156346868507631041) (1480869385651411699399094325776359538966589677090801831058379140509358954845674526175665848344001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1480869385651411699399094325776359538966589677090801831058379140509358954845674526175665848344001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1480869385651411699399094325776359538966589677090801831058379140509358954845674526175665848344001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34382069766836651524590419931800791251409846317113576973743391061631156346868507631041 : Int) * 1480869385651411699399094325776359538966589677090801831058379140509358954845674526175665848344001 = (34382069766836651524590419931800791251409846317113576973743391061631156346868507631041 : Int) * 1480869385651411699399094325776359538966589677090801831058379140509358954845674526175665848344001 := rfl
  have hBridge19 : (q11EdgeS004G011082P01LogP3 * (q11EdgeS004G011082P01LogY ^ 2)) = q11EdgeS004G011082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P01LogY ^ 2) 3 q11EdgeS004G011082P01LogP3 q11EdgeS004G011082P01LogP4 q11EdgeS004G011082P01LogP3_exact hBridge19
theorem q11EdgeS004G011082P01LogP5_exact : (q11EdgeS004G011082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G011082P01LogP5 := by
  have hBridge1 : q11EdgeS004G011082P01LogP5 = N3.frac (83255900313101637651576929893549985075264275602251396484547861271828493695012541834499029274667527138838449) (1633600823550351499164096392496296331988965263278085275437734853664119432643050714063489973198772524122512809801562851249) := rfl
  have hBridge2 : q11EdgeS004G011082P01LogP4 = N3.frac (34382069766836651524590419931800791251409846317113576973743391061631156346868507631041) (1480869385651411699399094325776359538966589677090801831058379140509358954845674526175665848344001) := rfl
  have hBridge3 : q11EdgeS004G011082P01LogY = N3.frac (-49208655833) (1050302971943) := rfl
  have hInt4 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49208655833 : Int) * (-49208655833 : Int) * (1103136332872298245195249 : Int) = (2421491808890644923889 : Int) * 1050302971943 * 1050302971943 := rfl
  have hBridge8 : (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogY) = N3.frac (2421491808890644923889) (1103136332872298245195249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P01LogY ^ 2) = (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogY) := pow_two q11EdgeS004G011082P01LogY
  have hBridge10 : (q11EdgeS004G011082P01LogY ^ 2) = N3.frac (2421491808890644923889) (1103136332872298245195249) := hBridge9.trans hBridge8
  have hInt11 : (1480869385651411699399094325776359538966589677090801831058379140509358954845674526175665848344001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1633600823550351499164096392496296331988965263278085275437734853664119432643050714063489973198772524122512809801562851249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34382069766836651524590419931800791251409846317113576973743391061631156346868507631041 : Int) * (2421491808890644923889 : Int) * (1633600823550351499164096392496296331988965263278085275437734853664119432643050714063489973198772524122512809801562851249 : Int) = (83255900313101637651576929893549985075264275602251396484547861271828493695012541834499029274667527138838449 : Int) * 1480869385651411699399094325776359538966589677090801831058379140509358954845674526175665848344001 * 1103136332872298245195249 := rfl
  have hBridge15 : (q11EdgeS004G011082P01LogP4 * (q11EdgeS004G011082P01LogY ^ 2)) = N3.frac (83255900313101637651576929893549985075264275602251396484547861271828493695012541834499029274667527138838449) (1633600823550351499164096392496296331988965263278085275437734853664119432643050714063489973198772524122512809801562851249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1633600823550351499164096392496296331988965263278085275437734853664119432643050714063489973198772524122512809801562851249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1633600823550351499164096392496296331988965263278085275437734853664119432643050714063489973198772524122512809801562851249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83255900313101637651576929893549985075264275602251396484547861271828493695012541834499029274667527138838449 : Int) * 1633600823550351499164096392496296331988965263278085275437734853664119432643050714063489973198772524122512809801562851249 = (83255900313101637651576929893549985075264275602251396484547861271828493695012541834499029274667527138838449 : Int) * 1633600823550351499164096392496296331988965263278085275437734853664119432643050714063489973198772524122512809801562851249 := rfl
  have hBridge19 : (q11EdgeS004G011082P01LogP4 * (q11EdgeS004G011082P01LogY ^ 2)) = q11EdgeS004G011082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P01LogY ^ 2) 4 q11EdgeS004G011082P01LogP4 q11EdgeS004G011082P01LogP5 q11EdgeS004G011082P01LogP4_exact hBridge19
theorem q11EdgeS004G011082P01LogP6_exact : (q11EdgeS004G011082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G011082P01LogP6 := by
  have hBridge1 : q11EdgeS004G011082P01LogP6 = N3.frac (201603480649991695642350473354731592324143822135281859624220559312677250730477940016352652873647415253095625473276404345471808161) (1802084421868501101831067569564139489301002520940422407777542732274054062506261523009973648580974360229458962350884917136602055670644103148516001) := rfl
  have hBridge2 : q11EdgeS004G011082P01LogP5 = N3.frac (83255900313101637651576929893549985075264275602251396484547861271828493695012541834499029274667527138838449) (1633600823550351499164096392496296331988965263278085275437734853664119432643050714063489973198772524122512809801562851249) := rfl
  have hBridge3 : q11EdgeS004G011082P01LogY = N3.frac (-49208655833) (1050302971943) := rfl
  have hInt4 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49208655833 : Int) * (-49208655833 : Int) * (1103136332872298245195249 : Int) = (2421491808890644923889 : Int) * 1050302971943 * 1050302971943 := rfl
  have hBridge8 : (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogY) = N3.frac (2421491808890644923889) (1103136332872298245195249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P01LogY ^ 2) = (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogY) := pow_two q11EdgeS004G011082P01LogY
  have hBridge10 : (q11EdgeS004G011082P01LogY ^ 2) = N3.frac (2421491808890644923889) (1103136332872298245195249) := hBridge9.trans hBridge8
  have hInt11 : (1633600823550351499164096392496296331988965263278085275437734853664119432643050714063489973198772524122512809801562851249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1802084421868501101831067569564139489301002520940422407777542732274054062506261523009973648580974360229458962350884917136602055670644103148516001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83255900313101637651576929893549985075264275602251396484547861271828493695012541834499029274667527138838449 : Int) * (2421491808890644923889 : Int) * (1802084421868501101831067569564139489301002520940422407777542732274054062506261523009973648580974360229458962350884917136602055670644103148516001 : Int) = (201603480649991695642350473354731592324143822135281859624220559312677250730477940016352652873647415253095625473276404345471808161 : Int) * 1633600823550351499164096392496296331988965263278085275437734853664119432643050714063489973198772524122512809801562851249 * 1103136332872298245195249 := rfl
  have hBridge15 : (q11EdgeS004G011082P01LogP5 * (q11EdgeS004G011082P01LogY ^ 2)) = N3.frac (201603480649991695642350473354731592324143822135281859624220559312677250730477940016352652873647415253095625473276404345471808161) (1802084421868501101831067569564139489301002520940422407777542732274054062506261523009973648580974360229458962350884917136602055670644103148516001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1802084421868501101831067569564139489301002520940422407777542732274054062506261523009973648580974360229458962350884917136602055670644103148516001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1802084421868501101831067569564139489301002520940422407777542732274054062506261523009973648580974360229458962350884917136602055670644103148516001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (201603480649991695642350473354731592324143822135281859624220559312677250730477940016352652873647415253095625473276404345471808161 : Int) * 1802084421868501101831067569564139489301002520940422407777542732274054062506261523009973648580974360229458962350884917136602055670644103148516001 = (201603480649991695642350473354731592324143822135281859624220559312677250730477940016352652873647415253095625473276404345471808161 : Int) * 1802084421868501101831067569564139489301002520940422407777542732274054062506261523009973648580974360229458962350884917136602055670644103148516001 := rfl
  have hBridge19 : (q11EdgeS004G011082P01LogP5 * (q11EdgeS004G011082P01LogY ^ 2)) = q11EdgeS004G011082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P01LogY ^ 2) 5 q11EdgeS004G011082P01LogP5 q11EdgeS004G011082P01LogP6 q11EdgeS004G011082P01LogP5_exact hBridge19
def q11EdgeS004G011082P01LogPositive : QI := ⟨((710571468923 : Rat) / 549755813888), ((177642867231 : Rat) / 137438953472)⟩
theorem q11EdgeS004G011082P01LogPositive_exact : logPos q11EdgeS004G011082P01LogArgument q11EdgeS004G011082P01LogK = q11EdgeS004G011082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G011082P01LogArgument q11EdgeS004G011082P01LogK q11EdgeS004G011082P01LogDown q11EdgeS004G011082P01LogUp q11EdgeS004G011082P01LogY q11EdgeS004G011082P01LogH0 q11EdgeS004G011082P01LogP6 q11EdgeS004G011082P01LogPositive
    q11EdgeS004G011082P01LogDown_exact q11EdgeS004G011082P01LogUp_exact q11EdgeS004G011082P01LogY_exact q11EdgeS004G011082P01LogH0_exact q11EdgeS004G011082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P01LogDown = N3.frac (500547158055) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G011082P01LogUp = N3.frac (1001094316111) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G011082P01LogY = N3.frac (-49208655833) (1050302971943) := rfl
  have hBridge7 : q11EdgeS004G011082P01LogH0 = N3.frac (5664574046685619062728255694228997364813275865893822779955882609656617823009441999128895523616484475742612664161588482901932) (5660426853601967944603593999999666790341764637258565479391751267946173834108170724229992757133746796084506885962415279577785) := rfl
  have hBridge8 : q11EdgeS004G011082P01LogP6 = N3.frac (201603480649991695642350473354731592324143822135281859624220559312677250730477940016352652873647415253095625473276404345471808161) (1802084421868501101831067569564139489301002520940422407777542732274054062506261523009973648580974360229458962350884917136602055670644103148516001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (500547158055 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500547158054 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G011082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1050302971943 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1050302971942 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-49208655833 : Int) * 1 < (0 : Int) * 1050302971943 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49208655832 rfl
  have hBridge16 : q11EdgeS004G011082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G011082P01LogY) = N3.frac (49208655833) (1050302971943) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-49208655833) (1050302971943))
  have hInt18 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5660426853601967944603593999999666790341764637258565479391751267946173834108170724229992757133746796084506885962415279577785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5945163146804111506610573967238613170905675287187692671138022876683304891719514772597988073074938874266411978103972955938900819741086255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-49208655833 : Int) * (5664574046685619062728255694228997364813275865893822779955882609656617823009441999128895523616484475742612664161588482901932 : Int) * (5945163146804111506610573967238613170905675287187692671138022876683304891719514772597988073074938874266411978103972955938900819741086255 : Int) = (-278746074703896702808338772461737215613760436394054188099544318262342388763285339644509305627057908052205663682954821153697776878769356 : Int) * 1050302971943 * 5660426853601967944603593999999666790341764637258565479391751267946173834108170724229992757133746796084506885962415279577785 := rfl
  have hBridge22 : (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogH0) = N3.frac (-278746074703896702808338772461737215613760436394054188099544318262342388763285339644509305627057908052205663682954821153697776878769356) (5945163146804111506610573967238613170905675287187692671138022876683304891719514772597988073074938874266411978103972955938900819741086255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5945163146804111506610573967238613170905675287187692671138022876683304891719514772597988073074938874266411978103972955938900819741086255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5945163146804111506610573967238613170905675287187692671138022876683304891719514772597988073074938874266411978103972955938900819741086255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-278746074703896702808338772461737215613760436394054188099544318262342388763285339644509305627057908052205663682954821153697776878769356 : Int) * (5945163146804111506610573967238613170905675287187692671138022876683304891719514772597988073074938874266411978103972955938900819741086255 : Int) = (-557492149407793405616677544923474431227520872788108376199088636524684777526570679289018611254115816104411327365909642307395553757538712 : Int) * 1 * 5945163146804111506610573967238613170905675287187692671138022876683304891719514772597988073074938874266411978103972955938900819741086255 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogH0)) = N3.frac (-557492149407793405616677544923474431227520872788108376199088636524684777526570679289018611254115816104411327365909642307395553757538712) (5945163146804111506610573967238613170905675287187692671138022876683304891719514772597988073074938874266411978103972955938900819741086255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1802084421868501101831067569564139489301002520940422407777542732274054062506261523009973648580974360229458962350884917136602055670644103148516001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1892734623980669688391940347441661598770249199433060746130544969321119364599379164663764801934712455235683811576091374444546428775400637517934199360389559943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49208655833 : Int) * (201603480649991695642350473354731592324143822135281859624220559312677250730477940016352652873647415253095625473276404345471808161 : Int) * (1892734623980669688391940347441661598770249199433060746130544969321119364599379164663764801934712455235683811576091374444546428775400637517934199360389559943 : Int) = (9920636294040316485172510302477623848770857919848252196696488214100297865004736793863516087215834092579617221752326320316067839798849653113 : Int) * 1050302971943 * 1802084421868501101831067569564139489301002520940422407777542732274054062506261523009973648580974360229458962350884917136602055670644103148516001 := rfl
  have hBridge32 : ((-q11EdgeS004G011082P01LogY) * q11EdgeS004G011082P01LogP6) = N3.frac (9920636294040316485172510302477623848770857919848252196696488214100297865004736793863516087215834092579617221752326320316067839798849653113) (1892734623980669688391940347441661598770249199433060746130544969321119364599379164663764801934712455235683811576091374444546428775400637517934199360389559943) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1050302971943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-49208655833 : Int) * (-49208655833 : Int) * (1103136332872298245195249 : Int) = (2421491808890644923889 : Int) * 1050302971943 * 1050302971943 := rfl
  have hBridge37 : (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogY) = N3.frac (2421491808890644923889) (1103136332872298245195249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G011082P01LogY ^ 2) = (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogY) := pow_two q11EdgeS004G011082P01LogY
  have hBridge39 : (q11EdgeS004G011082P01LogY ^ 2) = N3.frac (2421491808890644923889) (1103136332872298245195249) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1103136332872298245195249 - (2421491808890644923889 : Int) * 1) * (1103136332872298245195249 : Int) = (1100714841063407600271360 : Int) * 1 * 1103136332872298245195249 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G011082P01LogY ^ 2)) = N3.frac (1100714841063407600271360) (1103136332872298245195249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1892734623980669688391940347441661598770249199433060746130544969321119364599379164663764801934712455235683811576091374444546428775400637517934199360389559943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1103136332872298245195249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1888579886935213790333536573030624425337047803745979579239653831892793689419672764959977350385734326495633243807434467742668470850033179590477772660167147520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1100714841063407600271360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9920636294040316485172510302477623848770857919848252196696488214100297865004736793863516087215834092579617221752326320316067839798849653113 : Int) * 1103136332872298245195249 * (1888579886935213790333536573030624425337047803745979579239653831892793689419672764959977350385734326495633243807434467742668470850033179590477772660167147520 : Int) = (9920636294040316485172510302477623848770857919848252196696488214100297865004736793863516087215834092579617221752326320316067839798849653113 : Int) * 1892734623980669688391940347441661598770249199433060746130544969321119364599379164663764801934712455235683811576091374444546428775400637517934199360389559943 * (1100714841063407600271360 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G011082P01LogY) * q11EdgeS004G011082P01LogP6) / ((1 : Rat) - (q11EdgeS004G011082P01LogY ^ 2))) = N3.frac (9920636294040316485172510302477623848770857919848252196696488214100297865004736793863516087215834092579617221752326320316067839798849653113) (1888579886935213790333536573030624425337047803745979579239653831892793689419672764959977350385734326495633243807434467742668470850033179590477772660167147520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1888579886935213790333536573030624425337047803745979579239653831892793689419672764959977350385734326495633243807434467742668470850033179590477772660167147520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (944289943467606895166768286515312212668523901872989789619826915946396844709836382479988675192867163247816621903717233871334235425016589795238886330083573760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9920636294040316485172510302477623848770857919848252196696488214100297865004736793863516087215834092579617221752326320316067839798849653113 : Int) * (944289943467606895166768286515312212668523901872989789619826915946396844709836382479988675192867163247816621903717233871334235425016589795238886330083573760 : Int) = (9920636294040316485172510302477623848770857919848252196696488214100297865004736793863516087215834092579617221752326320316067839798849653113 : Int) * 1 * 1888579886935213790333536573030624425337047803745979579239653831892793689419672764959977350385734326495633243807434467742668470850033179590477772660167147520 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G011082P01LogY) * q11EdgeS004G011082P01LogP6) / ((1 : Rat) - (q11EdgeS004G011082P01LogY ^ 2)))) = N3.frac (9920636294040316485172510302477623848770857919848252196696488214100297865004736793863516087215834092579617221752326320316067839798849653113) (944289943467606895166768286515312212668523901872989789619826915946396844709836382479988675192867163247816621903717233871334235425016589795238886330083573760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G011082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G011082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G011082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G011082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1001094316111 : Int) * 549755813888 - (500547158055 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G011082P01LogUp - q11EdgeS004G011082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1001094316110 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (500547158055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1001094316110 : Int) = (1 : Int) * 1099511627776 * (500547158055 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G011082P01LogUp - q11EdgeS004G011082P01LogDown) / q11EdgeS004G011082P01LogDown) = N3.frac (1) (1001094316110) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5945163146804111506610573967238613170905675287187692671138022876683304891719514772597988073074938874266411978103972955938900819741086255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (944289943467606895166768286515312212668523901872989789619826915946396844709836382479988675192867163247816621903717233871334235425016589795238886330083573760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (10387189378143675846834451151668434339353762920602887685818096075410365291808200207279875427121538795725982840940889572584676589675182487747627749630919311360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-557492149407793405616677544923474431227520872788108376199088636524684777526570679289018611254115816104411327365909642307395553757538712 : Int) * 944289943467606895166768286515312212668523901872989789619826915946396844709836382479988675192867163247816621903717233871334235425016589795238886330083573760 - (9920636294040316485172510302477623848770857919848252196696488214100297865004736793863516087215834092579617221752326320316067839798849653113 : Int) * 5945163146804111506610573967238613170905675287187692671138022876683304891719514772597988073074938874266411978103972955938900819741086255) * (10387189378143675846834451151668434339353762920602887685818096075410365291808200207279875427121538795725982840940889572584676589675182487747627749630919311360 : Int) = (-974031559729360112282999871932356539090942514953989498622369432000040225669254344683762797538313458126894289487357748997902899764351159637692525251880953907 : Int) * 5945163146804111506610573967238613170905675287187692671138022876683304891719514772597988073074938874266411978103972955938900819741086255 * 944289943467606895166768286515312212668523901872989789619826915946396844709836382479988675192867163247816621903717233871334235425016589795238886330083573760 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082P01LogY) * q11EdgeS004G011082P01LogP6) / ((1 : Rat) - (q11EdgeS004G011082P01LogY ^ 2))))) = N3.frac (-974031559729360112282999871932356539090942514953989498622369432000040225669254344683762797538313458126894289487357748997902899764351159637692525251880953907) (10387189378143675846834451151668434339353762920602887685818096075410365291808200207279875427121538795725982840940889572584676589675182487747627749630919311360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G011082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (10387189378143675846834451151668434339353762920602887685818096075410365291808200207279875427121538795725982840940889572584676589675182487747627749630919311360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (990599572958343109782643428007930215773941318569458740789231879750286606961078663566577475273279075214956554502572018869846018760221718573344016039936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-974031559729360112282999871932356539090942514953989498622369432000040225669254344683762797538313458126894289487357748997902899764351159637692525251880953907 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 10387189378143675846834451151668434339353762920602887685818096075410365291808200207279875427121538795725982840940889572584676589675182487747627749630919311360) * (990599572958343109782643428007930215773941318569458740789231879750286606961078663566577475273279075214956554502572018869846018760221718573344016039936000000000000000000000 : Int) = (1280371713931621639679631842765429599359341811231394101785774254047175373396986820369743325190476758272437856449287852944679555242795923421354841107990744819268510084082749 : Int) * 10387189378143675846834451151668434339353762920602887685818096075410365291808200207279875427121538795725982840940889572584676589675182487747627749630919311360 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082P01LogY) * q11EdgeS004G011082P01LogP6) / ((1 : Rat) - (q11EdgeS004G011082P01LogY ^ 2))))) + ((q11EdgeS004G011082P01LogK : Rat) * L2.lo)) = N3.frac (1280371713931621639679631842765429599359341811231394101785774254047175373396986820369743325190476758272437856449287852944679555242795923421354841107990744819268510084082749) (990599572958343109782643428007930215773941318569458740789231879750286606961078663566577475273279075214956554502572018869846018760221718573344016039936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5945163146804111506610573967238613170905675287187692671138022876683304891719514772597988073074938874266411978103972955938900819741086255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (944289943467606895166768286515312212668523901872989789619826915946396844709836382479988675192867163247816621903717233871334235425016589795238886330083573760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3462396459381225282278150383889478113117920973534295895272698691803455097269400069093291809040512931908660946980296524194892196558394162582542583210306437120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-557492149407793405616677544923474431227520872788108376199088636524684777526570679289018611254115816104411327365909642307395553757538712 : Int) * 944289943467606895166768286515312212668523901872989789619826915946396844709836382479988675192867163247816621903717233871334235425016589795238886330083573760 + (9920636294040316485172510302477623848770857919848252196696488214100297865004736793863516087215834092579617221752326320316067839798849653113 : Int) * 5945163146804111506610573967238613170905675287187692671138022876683304891719514772597988073074938874266411978103972955938900819741086255) * (3462396459381225282278150383889478113117920973534295895272698691803455097269400069093291809040512931908660946980296524194892196558394162582542583210306437120 : Int) = (-324677186576453298009667134348464621765238620148754941887831731779497299448837878159069922478034664376513456913002570748774673737724037561400016559062861807 : Int) * 5945163146804111506610573967238613170905675287187692671138022876683304891719514772597988073074938874266411978103972955938900819741086255 * 944289943467606895166768286515312212668523901872989789619826915946396844709836382479988675192867163247816621903717233871334235425016589795238886330083573760 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082P01LogY) * q11EdgeS004G011082P01LogP6) / ((1 : Rat) - (q11EdgeS004G011082P01LogY ^ 2))))) = N3.frac (-324677186576453298009667134348464621765238620148754941887831731779497299448837878159069922478034664376513456913002570748774673737724037561400016559062861807) (3462396459381225282278150383889478113117920973534295895272698691803455097269400069093291809040512931908660946980296524194892196558394162582542583210306437120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3462396459381225282278150383889478113117920973534295895272698691803455097269400069093291809040512931908660946980296524194892196558394162582542583210306437120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1001094316110 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (296776839375533595623841461476240981124393226302939648166231316440296151194520005922282155060615394163599509741168273502419331133576642507075078560883408896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-324677186576453298009667134348464621765238620148754941887831731779497299448837878159069922478034664376513456913002570748774673737724037561400016559062861807 : Int) * 1001094316110 + (1 : Int) * 3462396459381225282278150383889478113117920973534295895272698691803455097269400069093291809040512931908660946980296524194892196558394162582542583210306437120) * (296776839375533595623841461476240981124393226302939648166231316440296151194520005922282155060615394163599509741168273502419331133576642507075078560883408896 : Int) = (-27829473134828115974119474323072804134650739882893584954595452916878607844480508074517203010078976114508896774888820638696417686591445252804185432813031247 : Int) * 3462396459381225282278150383889478113117920973534295895272698691803455097269400069093291809040512931908660946980296524194892196558394162582542583210306437120 * 1001094316110 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082P01LogY) * q11EdgeS004G011082P01LogP6) / ((1 : Rat) - (q11EdgeS004G011082P01LogY ^ 2))))) + ((q11EdgeS004G011082P01LogUp - q11EdgeS004G011082P01LogDown) / q11EdgeS004G011082P01LogDown)) = N3.frac (-27829473134828115974119474323072804134650739882893584954595452916878607844480508074517203010078976114508896774888820638696417686591445252804185432813031247) (296776839375533595623841461476240981124393226302939648166231316440296151194520005922282155060615394163599509741168273502419331133576642507075078560883408896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G011082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (296776839375533595623841461476240981124393226302939648166231316440296151194520005922282155060615394163599509741168273502419331133576642507075078560883408896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (141514224708334729968949061143990030824848759795636962969890268535755229565868380509511067896182725030708079214653145552835145537174531224763430862848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-27829473134828115974119474323072804134650739882893584954595452916878607844480508074517203010078976114508896774888820638696417686591445252804185432813031247 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 296776839375533595623841461476240981124393226302939648166231316440296151194520005922282155060615394163599509741168273502419331133576642507075078560883408896) * (141514224708334729968949061143990030824848759795636962969890268535755229565868380509511067896182725030708079214653145552835145537174531224763430862848000000000000000000000 : Int) = (182910244847515882460685308197254818805286509812133706101437110190639555383890169358753765546505236862134124631366412314390227993532346138401319326391223602752525163358053 : Int) * 296776839375533595623841461476240981124393226302939648166231316440296151194520005922282155060615394163599509741168273502419331133576642507075078560883408896 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082P01LogY) * q11EdgeS004G011082P01LogP6) / ((1 : Rat) - (q11EdgeS004G011082P01LogY ^ 2))))) + ((q11EdgeS004G011082P01LogUp - q11EdgeS004G011082P01LogDown) / q11EdgeS004G011082P01LogDown)) + ((q11EdgeS004G011082P01LogK : Rat) * L2.hi)) = N3.frac (182910244847515882460685308197254818805286509812133706101437110190639555383890169358753765546505236862134124631366412314390227993532346138401319326391223602752525163358053) (141514224708334729968949061143990030824848759795636962969890268535755229565868380509511067896182725030708079214653145552835145537174531224763430862848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (990599572958343109782643428007930215773941318569458740789231879750286606961078663566577475273279075214956554502572018869846018760221718573344016039936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1421142937846 : Int) * 990599572958343109782643428007930215773941318569458740789231879750286606961078663566577475273279075214956554502572018869846018760221718573344016039936000000000000000000000 ≤ (1280371713931621639679631842765429599359341811231394101785774254047175373396986820369743325190476758272437856449287852944679555242795923421354841107990744819268510084082749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 291581390520574812365641900789785536798658952949292237838645221487139400241640034254759088802459395321688727300412861165936882733765686525949335158702452168093980870836224 rfl
  have hInt115 : (1280371713931621639679631842765429599359341811231394101785774254047175373396986820369743325190476758272437856449287852944679555242795923421354841107990744819268510084082749 : Int) * 1099511627776 < ((1421142937846 : Int)+1) * 990599572958343109782643428007930215773941318569458740789231879750286606961078663566577475273279075214956554502572018869846018760221718573344016039936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 699018182437768297417001527218144678975282365620166502950586658263147206719438629311818386470819679893267827202159157703909136026456032047394680881233547831906019129163775 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082P01LogY) * q11EdgeS004G011082P01LogP6) / ((1 : Rat) - (q11EdgeS004G011082P01LogY ^ 2))))) + ((q11EdgeS004G011082P01LogK : Rat) * L2.lo))) = N3.frac (1421142937846) 1099511627776 := root129_rdn_cert (1421142937846 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (141514224708334729968949061143990030824848759795636962969890268535755229565868380509511067896182725030708079214653145552835145537174531224763430862848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1421142937848 : Int)-1) * 141514224708334729968949061143990030824848759795636962969890268535755229565868380509511067896182725030708079214653145552835145537174531224763430862848000000000000000000000 < (182910244847515882460685308197254818805286509812133706101437110190639555383890169358753765546505236862134124631366412314390227993532346138401319326391223602752525163358053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55569979227487699189454825154850812166994263652093568484641310501880003837037115264035763522866884919972148832529361262488046396565180907505253854564136458213164348080127 rfl
  have hInt119 : (182910244847515882460685308197254818805286509812133706101437110190639555383890169358753765546505236862134124631366412314390227993532346138401319326391223602752525163358053 : Int) * 1099511627776 ≤ (1421142937848 : Int) * 141514224708334729968949061143990030824848759795636962969890268535755229565868380509511067896182725030708079214653145552835145537174531224763430862848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85944245480847030779494235989139218657854496143543394485248958033875225728831265245475304373315840110735930382123784290347099140609350317258177008283863541786835651919872 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082P01LogY) * q11EdgeS004G011082P01LogP6) / ((1 : Rat) - (q11EdgeS004G011082P01LogY ^ 2))))) + ((q11EdgeS004G011082P01LogUp - q11EdgeS004G011082P01LogDown) / q11EdgeS004G011082P01LogDown)) + ((q11EdgeS004G011082P01LogK : Rat) * L2.hi))) = N3.frac (1421142937848) 1099511627776 := root129_rup_cert (1421142937848 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G011082P01LogPositive.lo = N3.frac (710571468923) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G011082P01LogPositive.hi = N3.frac (177642867231) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1421142937846 : Int) * 549755813888 = (710571468923 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082P01LogY) * q11EdgeS004G011082P01LogP6) / ((1 : Rat) - (q11EdgeS004G011082P01LogY ^ 2))))) + ((q11EdgeS004G011082P01LogK : Rat) * L2.lo))) = q11EdgeS004G011082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1421142937848 : Int) * 137438953472 = (177642867231 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G011082P01LogY * q11EdgeS004G011082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082P01LogY) * q11EdgeS004G011082P01LogP6) / ((1 : Rat) - (q11EdgeS004G011082P01LogY ^ 2))))) + ((q11EdgeS004G011082P01LogUp - q11EdgeS004G011082P01LogDown) / q11EdgeS004G011082P01LogDown)) + ((q11EdgeS004G011082P01LogK : Rat) * L2.hi))) = q11EdgeS004G011082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G011082P01LogValue : QI := ⟨((710571468923 : Rat) / 549755813888), ((177642867231 : Rat) / 137438953472)⟩
theorem q11EdgeS004G011082P01LogValue_exact : logI q11EdgeS004G011082P01LogArgument = q11EdgeS004G011082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G011082P01LogArgument q11EdgeS004G011082P01LogK q11EdgeS004G011082P01LogPositive q11EdgeS004G011082P01LogValue q11EdgeS004G011082P01LogK_exact q11EdgeS004G011082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P01LogArgument = N3.frac (27888948785969269332830400365372050552902289) (7657675950990373874661516409851520506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7657675950990373874661516409851520506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7657675950990373874661516409851520506249999 rfl
  have hInt7 : (0 : Int) * 7657675950990373874661516409851520506250000 < (27888948785969269332830400365372050552902289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27888948785969269332830400365372050552902288 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G011082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082P01LogPositive.lo = N3.frac (710571468923) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G011082P01LogPositive.hi = N3.frac (177642867231) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G011082P01LogValue.lo = N3.frac (710571468923) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G011082P01LogValue.hi = N3.frac (177642867231) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (710571468923 : Int) * 549755813888 = (710571468923 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G011082P01LogPositive.lo = q11EdgeS004G011082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (177642867231 : Int) * 137438953472 = (177642867231 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G011082P01LogPositive.hi = q11EdgeS004G011082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G011082P01AtanMagnitude : Rat := ((4938139978447023671767 : Rat) / 1871823266025000000000)
def q11EdgeS004G011082P01AtanReduced : Rat := ((1871823266025000000000 : Rat) / 4938139978447023671767)
def q11EdgeS004G011082P01AtanRatio : Rat := ((-1194493446397023671767 : Rat) / 11748103222919047343534)
def q11EdgeS004G011082P01AtanDown : Rat := ((-27948329375 : Rat) / 274877906944)
def q11EdgeS004G011082P01AtanUp : Rat := ((-111793317499 : Rat) / 1099511627776)
def q11EdgeS004G011082P01AtanIndex : Nat := 2
theorem q11EdgeS004G011082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G011082P01AtanArgument = q11EdgeS004G011082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G011082P01AtanArgument = N3.frac (4938139978447023671767) (1871823266025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1871823266025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1871823266024999999999 rfl
  have hInt5 : (0 : Int) * 1871823266025000000000 ≤ (4938139978447023671767 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4938139978447023671767 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G011082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G011082P01AtanMagnitude = N3.frac (4938139978447023671767) (1871823266025000000000) := rfl
  have hInt8 : (1871823266025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1871823266025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4938139978447023671767 : Int) * 1871823266025000000000 = (4938139978447023671767 : Int) * 1871823266025000000000 := rfl
  have hBridge11 : q11EdgeS004G011082P01AtanArgument = q11EdgeS004G011082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G011082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G011082P01AtanMagnitude = q11EdgeS004G011082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G011082P01AtanMagnitude = N3.frac (4938139978447023671767) (1871823266025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1871823266025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1871823266024999999999 rfl
  have hInt5 : (1 : Int) * 1871823266025000000000 < (4938139978447023671767 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3066316712422023671766 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G011082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1871823266025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4938139978447023671767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4938139978447023671767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1871823266025000000000 * (4938139978447023671767 : Int) = (1871823266025000000000 : Int) * 1 * (4938139978447023671767 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G011082P01AtanMagnitude) = N3.frac (1871823266025000000000) (4938139978447023671767) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G011082P01AtanReduced = N3.frac (1871823266025000000000) (4938139978447023671767) := rfl
  have hInt14 : (4938139978447023671767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4938139978447023671767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1871823266025000000000 : Int) * 4938139978447023671767 = (1871823266025000000000 : Int) * 4938139978447023671767 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G011082P01AtanMagnitude) = q11EdgeS004G011082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G011082P01AtanIndex_exact : atIdx q11EdgeS004G011082P01AtanReduced = q11EdgeS004G011082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G011082P01AtanReduced = N3.frac (1871823266025000000000) (4938139978447023671767) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4938139978447023671767 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4938139978447023671766 rfl
  have hInt12 : (1 : Int) * 4938139978447023671767 ≤ (1871823266025000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10036446149752976328233 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G011082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (4938139978447023671767 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4938139978447023671766 rfl
  have hInt24 : (3 : Int) * 4938139978447023671767 ≤ (1871823266025000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160166192858928984699 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G011082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (4938139978447023671767 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4938139978447023671766 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1871823266025000000000 : Int) * 8 < (5 : Int) * 4938139978447023671767 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9716113764035118358834 rfl
  have hBridge37 : q11EdgeS004G011082P01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G011082P01AtanIndex]
theorem q11EdgeS004G011082P01AtanRatio_exact : (q11EdgeS004G011082P01AtanReduced - (q11EdgeS004G011082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G011082P01AtanReduced * ((q11EdgeS004G011082P01AtanIndex : Rat) / 4)) = q11EdgeS004G011082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G011082P01AtanReduced = N3.frac (1871823266025000000000) (4938139978447023671767) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G011082P01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G011082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G011082P01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G011082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4938139978447023671767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9876279956894047343534 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1871823266025000000000 : Int) * 2 - (1 : Int) * 4938139978447023671767) * (9876279956894047343534 : Int) = (-1194493446397023671767 : Int) * 4938139978447023671767 * 2 := rfl
  have hBridge16 : (q11EdgeS004G011082P01AtanReduced - ((q11EdgeS004G011082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1194493446397023671767) (9876279956894047343534) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4938139978447023671767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4938139978447023671767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1871823266025000000000 : Int) * (1 : Int) * (4938139978447023671767 : Int) = (935911633012500000000 : Int) * 4938139978447023671767 * 2 := rfl
  have hBridge22 : (q11EdgeS004G011082P01AtanReduced * ((q11EdgeS004G011082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (935911633012500000000) (4938139978447023671767) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4938139978447023671767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4938139978447023671767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4938139978447023671767 + (935911633012500000000 : Int) * 1) * (4938139978447023671767 : Int) = (5874051611459523671767 : Int) * 1 * 4938139978447023671767 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G011082P01AtanReduced * ((q11EdgeS004G011082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5874051611459523671767) (4938139978447023671767) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9876279956894047343534 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4938139978447023671767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11748103222919047343534 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5874051611459523671767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1194493446397023671767 : Int) * 4938139978447023671767 * (11748103222919047343534 : Int) = (-1194493446397023671767 : Int) * 9876279956894047343534 * (5874051611459523671767 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G011082P01AtanReduced - ((q11EdgeS004G011082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G011082P01AtanReduced * ((q11EdgeS004G011082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1194493446397023671767) (11748103222919047343534) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G011082P01AtanRatio = N3.frac (-1194493446397023671767) (11748103222919047343534) := rfl
  have hInt35 : (11748103222919047343534 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (11748103222919047343534 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1194493446397023671767 : Int) * 11748103222919047343534 = (-1194493446397023671767 : Int) * 11748103222919047343534 := rfl
  have hBridge38 : ((q11EdgeS004G011082P01AtanReduced - ((q11EdgeS004G011082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G011082P01AtanReduced * ((q11EdgeS004G011082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G011082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G011082P01AtanDown_exact : rdn q11EdgeS004G011082P01AtanRatio = q11EdgeS004G011082P01AtanDown := by
  have hBridge1 : q11EdgeS004G011082P01AtanRatio = N3.frac (-1194493446397023671767) (11748103222919047343534) := rfl
  have hInt2 : 0 < (11748103222919047343534 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-111793317500 : Int) * 11748103222919047343534 ≤ (-1194493446397023671767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6806636767089529844808 rfl
  have hInt4 : (-1194493446397023671767 : Int) * 1099511627776 < ((-111793317500 : Int)+1) * 11748103222919047343534 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4941466455829517498725 rfl
  have hBridge5 : (rdn q11EdgeS004G011082P01AtanRatio) = N3.frac (-111793317500) 1099511627776 := root129_rdn_cert (-111793317500 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G011082P01AtanDown = N3.frac (-27948329375) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-111793317500 : Int) * 274877906944 = (-27948329375 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G011082P01AtanRatio) = q11EdgeS004G011082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G011082P01AtanUp_exact : rup q11EdgeS004G011082P01AtanRatio = q11EdgeS004G011082P01AtanUp := by
  have hBridge1 : q11EdgeS004G011082P01AtanRatio = N3.frac (-1194493446397023671767) (11748103222919047343534) := rfl
  have hInt2 : 0 < (11748103222919047343534 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-111793317499 : Int)-1) * 11748103222919047343534 < (-1194493446397023671767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6806636767089529844807 rfl
  have hInt4 : (-1194493446397023671767 : Int) * 1099511627776 ≤ (-111793317499 : Int) * 11748103222919047343534 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4941466455829517498726 rfl
  have hBridge5 : (rup q11EdgeS004G011082P01AtanRatio) = N3.frac (-111793317499) 1099511627776 := root129_rup_cert (-111793317499 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G011082P01AtanUp = N3.frac (-111793317499) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-111793317499 : Int) * 1099511627776 = (-111793317499 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G011082P01AtanRatio) = q11EdgeS004G011082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G011082P01AtanH0 : Rat := ((1700754723046640350780191918345136231056624144106740506962347447786032970450295939383209564224186465804520985393054593 : Rat) / (693 * 2 ^ 380))
def q11EdgeS004G011082P01AtanH1 : Rat := ((7482527374926115118757271963414802066254870837244373311270161956238340230331777514932308811071 : Rat) / (693 * 2 ^ 304))
def q11EdgeS004G011082P01AtanH2 : Rat := ((296742111470820044324406242764556447889659084814554462305664078507760133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G011082P01AtanH3 : Rat := ((560684066516618422831522939896144330736429772479 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G011082P01AtanH4 : Rat := ((824106518951376166594871 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G011082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G011082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G011082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G011082P01AtanP1 : Rat := ((781109114853487890625 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G011082P01AtanP2 : Rat := ((610131449307199336840086891943511962890625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G011082P01AtanP3 : Rat := ((476579236312622191493723511475054981728477304518222808837890625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G011082P01AtanP4 : Rat := ((372260385433703554130534025889791927615029754562673226192399882711470127105712890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G011082P01AtanP5 : Rat := ((290775980161138420032613595506063425885195675690391573450974507102575224922920824610628187656402587890625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G011082P01AtanP6 : Rat := ((227127768484322186455181534402376205555156912711369780911720514284426224975519412828605801454529000693582929670810699462890625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G011082P01AtanH6_exact : hsum (-q11EdgeS004G011082P01AtanDown ^ 2) 6 0 = q11EdgeS004G011082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G011082P01AtanDown = N3.frac (-27948329375) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27948329375 : Int) * (-27948329375 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (781109114853487890625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G011082P01AtanDown * q11EdgeS004G011082P01AtanDown) = N3.frac (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P01AtanDown ^ 2) = (q11EdgeS004G011082P01AtanDown * q11EdgeS004G011082P01AtanDown) := pow_two q11EdgeS004G011082P01AtanDown
  have hBridge8 : (q11EdgeS004G011082P01AtanDown ^ 2) = N3.frac (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P01AtanDown ^ 2)) = N3.frac (-781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G011082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G011082P01AtanH5_exact : hsum (-q11EdgeS004G011082P01AtanDown ^ 2) 5 1 = q11EdgeS004G011082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G011082P01AtanDown = N3.frac (-27948329375) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27948329375 : Int) * (-27948329375 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (781109114853487890625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G011082P01AtanDown * q11EdgeS004G011082P01AtanDown) = N3.frac (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P01AtanDown ^ 2) = (q11EdgeS004G011082P01AtanDown * q11EdgeS004G011082P01AtanDown) := pow_two q11EdgeS004G011082P01AtanDown
  have hBridge8 : (q11EdgeS004G011082P01AtanDown ^ 2) = N3.frac (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P01AtanDown ^ 2)) = N3.frac (-781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-781109114853487890625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P01AtanDown ^ 2)) * q11EdgeS004G011082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G011082P01AtanDown ^ 2)) * q11EdgeS004G011082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G011082P01AtanDown ^ 2)) * q11EdgeS004G011082P01AtanH6)) = q11EdgeS004G011082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P01AtanDown ^ 2) 5 0 q11EdgeS004G011082P01AtanH6 q11EdgeS004G011082P01AtanH5 q11EdgeS004G011082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a9a707a9edf9e31f : q11EdgeS004G011082P01AtanH4 = N3.frac (824106518951376166594871) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G011082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P01AtanH4_exact : hsum (-q11EdgeS004G011082P01AtanDown ^ 2) 4 2 = q11EdgeS004G011082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G011082P01AtanDown = N3.frac (-27948329375) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27948329375 : Int) * (-27948329375 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (781109114853487890625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G011082P01AtanDown * q11EdgeS004G011082P01AtanDown) = N3.frac (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P01AtanDown ^ 2) = (q11EdgeS004G011082P01AtanDown * q11EdgeS004G011082P01AtanDown) := pow_two q11EdgeS004G011082P01AtanDown
  have hBridge8 : (q11EdgeS004G011082P01AtanDown ^ 2) = N3.frac (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P01AtanDown ^ 2)) = N3.frac (-781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P01AtanH4 = N3.frac (824106518951376166594871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a9a707a9edf9e31f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-781109114853487890625 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-781109114853487890625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P01AtanDown ^ 2)) * q11EdgeS004G011082P01AtanH5) = N3.frac (-781109114853487890625) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-781109114853487890625 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (824106518951376166594871 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G011082P01AtanDown ^ 2)) * q11EdgeS004G011082P01AtanH5)) = N3.frac (824106518951376166594871) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (824106518951376166594871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (824106518951376166594871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G011082P01AtanDown ^ 2)) * q11EdgeS004G011082P01AtanH5)) = q11EdgeS004G011082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P01AtanDown ^ 2) 4 1 q11EdgeS004G011082P01AtanH5 q11EdgeS004G011082P01AtanH4 q11EdgeS004G011082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b05ad8d1a2ac6b98 : q11EdgeS004G011082P01AtanH3 = N3.frac (560684066516618422831522939896144330736429772479) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G011082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P01AtanH3_exact : hsum (-q11EdgeS004G011082P01AtanDown ^ 2) 3 3 = q11EdgeS004G011082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G011082P01AtanDown = N3.frac (-27948329375) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27948329375 : Int) * (-27948329375 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (781109114853487890625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G011082P01AtanDown * q11EdgeS004G011082P01AtanDown) = N3.frac (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P01AtanDown ^ 2) = (q11EdgeS004G011082P01AtanDown * q11EdgeS004G011082P01AtanDown) := pow_two q11EdgeS004G011082P01AtanDown
  have hBridge8 : (q11EdgeS004G011082P01AtanDown ^ 2) = N3.frac (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P01AtanDown ^ 2)) = N3.frac (-781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P01AtanH3 = N3.frac (560684066516618422831522939896144330736429772479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b05ad8d1a2ac6b98
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P01AtanH4 = N3.frac (824106518951376166594871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a9a707a9edf9e31f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-781109114853487890625 : Int) * (824106518951376166594871 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-643717113563098581079757715122249038733984375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P01AtanDown ^ 2)) * q11EdgeS004G011082P01AtanH4) = N3.frac (-643717113563098581079757715122249038733984375) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-643717113563098581079757715122249038733984375 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (560684066516618422831522939896144330736429772479 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G011082P01AtanDown ^ 2)) * q11EdgeS004G011082P01AtanH4)) = N3.frac (560684066516618422831522939896144330736429772479) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (560684066516618422831522939896144330736429772479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (560684066516618422831522939896144330736429772479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G011082P01AtanDown ^ 2)) * q11EdgeS004G011082P01AtanH4)) = q11EdgeS004G011082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P01AtanDown ^ 2) 3 2 q11EdgeS004G011082P01AtanH4 q11EdgeS004G011082P01AtanH3 q11EdgeS004G011082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9a0560d1b71d9757 : q11EdgeS004G011082P01AtanH2 = N3.frac (296742111470820044324406242764556447889659084814554462305664078507760133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G011082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P01AtanH2_exact : hsum (-q11EdgeS004G011082P01AtanDown ^ 2) 2 4 = q11EdgeS004G011082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G011082P01AtanDown = N3.frac (-27948329375) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27948329375 : Int) * (-27948329375 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (781109114853487890625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G011082P01AtanDown * q11EdgeS004G011082P01AtanDown) = N3.frac (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P01AtanDown ^ 2) = (q11EdgeS004G011082P01AtanDown * q11EdgeS004G011082P01AtanDown) := pow_two q11EdgeS004G011082P01AtanDown
  have hBridge8 : (q11EdgeS004G011082P01AtanDown ^ 2) = N3.frac (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P01AtanDown ^ 2)) = N3.frac (-781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P01AtanH2 = N3.frac (296742111470820044324406242764556447889659084814554462305664078507760133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9a0560d1b71d9757
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P01AtanH3 = N3.frac (560684066516618422831522939896144330736429772479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b05ad8d1a2ac6b98
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-781109114853487890625 : Int) * (560684066516618422831522939896144330736429772479 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-437955434909249943772324104063443403925914508515081072962550387109375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P01AtanDown ^ 2)) * q11EdgeS004G011082P01AtanH3) = N3.frac (-437955434909249943772324104063443403925914508515081072962550387109375) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-437955434909249943772324104063443403925914508515081072962550387109375 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (296742111470820044324406242764556447889659084814554462305664078507760133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G011082P01AtanDown ^ 2)) * q11EdgeS004G011082P01AtanH3)) = N3.frac (296742111470820044324406242764556447889659084814554462305664078507760133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (296742111470820044324406242764556447889659084814554462305664078507760133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (296742111470820044324406242764556447889659084814554462305664078507760133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G011082P01AtanDown ^ 2)) * q11EdgeS004G011082P01AtanH3)) = q11EdgeS004G011082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P01AtanDown ^ 2) 2 3 q11EdgeS004G011082P01AtanH3 q11EdgeS004G011082P01AtanH2 q11EdgeS004G011082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4d37ca27616e66e3 : q11EdgeS004G011082P01AtanH1 = N3.frac (7482527374926115118757271963414802066254870837244373311270161956238340230331777514932308811071) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G011082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P01AtanH1_exact : hsum (-q11EdgeS004G011082P01AtanDown ^ 2) 1 5 = q11EdgeS004G011082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G011082P01AtanDown = N3.frac (-27948329375) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27948329375 : Int) * (-27948329375 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (781109114853487890625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G011082P01AtanDown * q11EdgeS004G011082P01AtanDown) = N3.frac (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P01AtanDown ^ 2) = (q11EdgeS004G011082P01AtanDown * q11EdgeS004G011082P01AtanDown) := pow_two q11EdgeS004G011082P01AtanDown
  have hBridge8 : (q11EdgeS004G011082P01AtanDown ^ 2) = N3.frac (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P01AtanDown ^ 2)) = N3.frac (-781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P01AtanH1 = N3.frac (7482527374926115118757271963414802066254870837244373311270161956238340230331777514932308811071) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4d37ca27616e66e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P01AtanH2 = N3.frac (296742111470820044324406242764556447889659084814554462305664078507760133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9a0560d1b71d9757
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-781109114853487890625 : Int) * (296742111470820044324406242764556447889659084814554462305664078507760133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-46357593606145456090903300946259616991356345744927071081013144575453053593514951121527890625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P01AtanDown ^ 2)) * q11EdgeS004G011082P01AtanH2) = N3.frac (-46357593606145456090903300946259616991356345744927071081013144575453053593514951121527890625) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-46357593606145456090903300946259616991356345744927071081013144575453053593514951121527890625 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7482527374926115118757271963414802066254870837244373311270161956238340230331777514932308811071 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G011082P01AtanDown ^ 2)) * q11EdgeS004G011082P01AtanH2)) = N3.frac (7482527374926115118757271963414802066254870837244373311270161956238340230331777514932308811071) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7482527374926115118757271963414802066254870837244373311270161956238340230331777514932308811071 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7482527374926115118757271963414802066254870837244373311270161956238340230331777514932308811071 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G011082P01AtanDown ^ 2)) * q11EdgeS004G011082P01AtanH2)) = q11EdgeS004G011082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P01AtanDown ^ 2) 1 4 q11EdgeS004G011082P01AtanH2 q11EdgeS004G011082P01AtanH1 q11EdgeS004G011082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_150f03ea0e494c6a : q11EdgeS004G011082P01AtanH0 = N3.frac (1700754723046640350780191918345136231056624144106740506962347447786032970450295939383209564224186465804520985393054593) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G011082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P01AtanH0_exact : hsum (-q11EdgeS004G011082P01AtanDown ^ 2) 0 6 = q11EdgeS004G011082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G011082P01AtanDown = N3.frac (-27948329375) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27948329375 : Int) * (-27948329375 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (781109114853487890625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G011082P01AtanDown * q11EdgeS004G011082P01AtanDown) = N3.frac (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P01AtanDown ^ 2) = (q11EdgeS004G011082P01AtanDown * q11EdgeS004G011082P01AtanDown) := pow_two q11EdgeS004G011082P01AtanDown
  have hBridge8 : (q11EdgeS004G011082P01AtanDown ^ 2) = N3.frac (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P01AtanDown ^ 2)) = N3.frac (-781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P01AtanH0 = N3.frac (1700754723046640350780191918345136231056624144106740506962347447786032970450295939383209564224186465804520985393054593) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_150f03ea0e494c6a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P01AtanH1 = N3.frac (7482527374926115118757271963414802066254870837244373311270161956238340230331777514932308811071) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4d37ca27616e66e3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-781109114853487890625 : Int) * (7482527374926115118757271963414802066254870837244373311270161956238340230331777514932308811071 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-5844670334695530101644005992334041875892063045294151843163010285359853777676995223670842940516442887916089437109375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P01AtanDown ^ 2)) * q11EdgeS004G011082P01AtanH1) = N3.frac (-5844670334695530101644005992334041875892063045294151843163010285359853777676995223670842940516442887916089437109375) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-5844670334695530101644005992334041875892063045294151843163010285359853777676995223670842940516442887916089437109375 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1700754723046640350780191918345136231056624144106740506962347447786032970450295939383209564224186465804520985393054593 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G011082P01AtanDown ^ 2)) * q11EdgeS004G011082P01AtanH1)) = N3.frac (1700754723046640350780191918345136231056624144106740506962347447786032970450295939383209564224186465804520985393054593) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1700754723046640350780191918345136231056624144106740506962347447786032970450295939383209564224186465804520985393054593 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1700754723046640350780191918345136231056624144106740506962347447786032970450295939383209564224186465804520985393054593 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G011082P01AtanDown ^ 2)) * q11EdgeS004G011082P01AtanH1)) = q11EdgeS004G011082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P01AtanDown ^ 2) 0 5 q11EdgeS004G011082P01AtanH1 q11EdgeS004G011082P01AtanH0 q11EdgeS004G011082P01AtanH1_exact hBridge33
theorem q11EdgeS004G011082P01AtanP0_exact : (q11EdgeS004G011082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G011082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G011082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G011082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c6d731f23788431d : q11EdgeS004G011082P01AtanP1 = N3.frac (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G011082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P01AtanP1_exact : (q11EdgeS004G011082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G011082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G011082P01AtanP1 = N3.frac (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c6d731f23788431d
  have hBridge2 : q11EdgeS004G011082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G011082P01AtanDown = N3.frac (-27948329375) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27948329375 : Int) * (-27948329375 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (781109114853487890625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G011082P01AtanDown * q11EdgeS004G011082P01AtanDown) = N3.frac (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P01AtanDown ^ 2) = (q11EdgeS004G011082P01AtanDown * q11EdgeS004G011082P01AtanDown) := pow_two q11EdgeS004G011082P01AtanDown
  have hBridge10 : (q11EdgeS004G011082P01AtanDown ^ 2) = N3.frac (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (781109114853487890625 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (781109114853487890625 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P01AtanP0 * (q11EdgeS004G011082P01AtanDown ^ 2)) = N3.frac (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (781109114853487890625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (781109114853487890625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P01AtanP0 * (q11EdgeS004G011082P01AtanDown ^ 2)) = q11EdgeS004G011082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P01AtanDown ^ 2) 0 q11EdgeS004G011082P01AtanP0 q11EdgeS004G011082P01AtanP1 q11EdgeS004G011082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_df9cc73ad8a20eec : q11EdgeS004G011082P01AtanP2 = N3.frac (610131449307199336840086891943511962890625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G011082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P01AtanP2_exact : (q11EdgeS004G011082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G011082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G011082P01AtanP2 = N3.frac (610131449307199336840086891943511962890625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_df9cc73ad8a20eec
  have hBridge2 : q11EdgeS004G011082P01AtanP1 = N3.frac (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c6d731f23788431d
  have hBridge3 : q11EdgeS004G011082P01AtanDown = N3.frac (-27948329375) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27948329375 : Int) * (-27948329375 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (781109114853487890625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G011082P01AtanDown * q11EdgeS004G011082P01AtanDown) = N3.frac (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P01AtanDown ^ 2) = (q11EdgeS004G011082P01AtanDown * q11EdgeS004G011082P01AtanDown) := pow_two q11EdgeS004G011082P01AtanDown
  have hBridge10 : (q11EdgeS004G011082P01AtanDown ^ 2) = N3.frac (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (781109114853487890625 : Int) * (781109114853487890625 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (610131449307199336840086891943511962890625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P01AtanP1 * (q11EdgeS004G011082P01AtanDown ^ 2)) = N3.frac (610131449307199336840086891943511962890625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (610131449307199336840086891943511962890625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (610131449307199336840086891943511962890625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P01AtanP1 * (q11EdgeS004G011082P01AtanDown ^ 2)) = q11EdgeS004G011082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P01AtanDown ^ 2) 1 q11EdgeS004G011082P01AtanP1 q11EdgeS004G011082P01AtanP2 q11EdgeS004G011082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ec20747c94f30dab : q11EdgeS004G011082P01AtanP3 = N3.frac (476579236312622191493723511475054981728477304518222808837890625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G011082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P01AtanP3_exact : (q11EdgeS004G011082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G011082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G011082P01AtanP3 = N3.frac (476579236312622191493723511475054981728477304518222808837890625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ec20747c94f30dab
  have hBridge2 : q11EdgeS004G011082P01AtanP2 = N3.frac (610131449307199336840086891943511962890625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_df9cc73ad8a20eec
  have hBridge3 : q11EdgeS004G011082P01AtanDown = N3.frac (-27948329375) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27948329375 : Int) * (-27948329375 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (781109114853487890625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G011082P01AtanDown * q11EdgeS004G011082P01AtanDown) = N3.frac (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P01AtanDown ^ 2) = (q11EdgeS004G011082P01AtanDown * q11EdgeS004G011082P01AtanDown) := pow_two q11EdgeS004G011082P01AtanDown
  have hBridge10 : (q11EdgeS004G011082P01AtanDown ^ 2) = N3.frac (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (610131449307199336840086891943511962890625 : Int) * (781109114853487890625 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (476579236312622191493723511475054981728477304518222808837890625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P01AtanP2 * (q11EdgeS004G011082P01AtanDown ^ 2)) = N3.frac (476579236312622191493723511475054981728477304518222808837890625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (476579236312622191493723511475054981728477304518222808837890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (476579236312622191493723511475054981728477304518222808837890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P01AtanP2 * (q11EdgeS004G011082P01AtanDown ^ 2)) = q11EdgeS004G011082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P01AtanDown ^ 2) 2 q11EdgeS004G011082P01AtanP2 q11EdgeS004G011082P01AtanP3 q11EdgeS004G011082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e1e54a8cf201346d : q11EdgeS004G011082P01AtanP4 = N3.frac (372260385433703554130534025889791927615029754562673226192399882711470127105712890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G011082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P01AtanP4_exact : (q11EdgeS004G011082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G011082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G011082P01AtanP4 = N3.frac (372260385433703554130534025889791927615029754562673226192399882711470127105712890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e1e54a8cf201346d
  have hBridge2 : q11EdgeS004G011082P01AtanP3 = N3.frac (476579236312622191493723511475054981728477304518222808837890625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ec20747c94f30dab
  have hBridge3 : q11EdgeS004G011082P01AtanDown = N3.frac (-27948329375) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27948329375 : Int) * (-27948329375 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (781109114853487890625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G011082P01AtanDown * q11EdgeS004G011082P01AtanDown) = N3.frac (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P01AtanDown ^ 2) = (q11EdgeS004G011082P01AtanDown * q11EdgeS004G011082P01AtanDown) := pow_two q11EdgeS004G011082P01AtanDown
  have hBridge10 : (q11EdgeS004G011082P01AtanDown ^ 2) = N3.frac (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (476579236312622191493723511475054981728477304518222808837890625 : Int) * (781109114853487890625 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (372260385433703554130534025889791927615029754562673226192399882711470127105712890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P01AtanP3 * (q11EdgeS004G011082P01AtanDown ^ 2)) = N3.frac (372260385433703554130534025889791927615029754562673226192399882711470127105712890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (372260385433703554130534025889791927615029754562673226192399882711470127105712890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (372260385433703554130534025889791927615029754562673226192399882711470127105712890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P01AtanP3 * (q11EdgeS004G011082P01AtanDown ^ 2)) = q11EdgeS004G011082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P01AtanDown ^ 2) 3 q11EdgeS004G011082P01AtanP3 q11EdgeS004G011082P01AtanP4 q11EdgeS004G011082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9af370cbba01fbae : q11EdgeS004G011082P01AtanP5 = N3.frac (290775980161138420032613595506063425885195675690391573450974507102575224922920824610628187656402587890625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G011082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P01AtanP5_exact : (q11EdgeS004G011082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G011082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G011082P01AtanP5 = N3.frac (290775980161138420032613595506063425885195675690391573450974507102575224922920824610628187656402587890625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9af370cbba01fbae
  have hBridge2 : q11EdgeS004G011082P01AtanP4 = N3.frac (372260385433703554130534025889791927615029754562673226192399882711470127105712890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e1e54a8cf201346d
  have hBridge3 : q11EdgeS004G011082P01AtanDown = N3.frac (-27948329375) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27948329375 : Int) * (-27948329375 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (781109114853487890625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G011082P01AtanDown * q11EdgeS004G011082P01AtanDown) = N3.frac (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P01AtanDown ^ 2) = (q11EdgeS004G011082P01AtanDown * q11EdgeS004G011082P01AtanDown) := pow_two q11EdgeS004G011082P01AtanDown
  have hBridge10 : (q11EdgeS004G011082P01AtanDown ^ 2) = N3.frac (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (372260385433703554130534025889791927615029754562673226192399882711470127105712890625 : Int) * (781109114853487890625 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (290775980161138420032613595506063425885195675690391573450974507102575224922920824610628187656402587890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P01AtanP4 * (q11EdgeS004G011082P01AtanDown ^ 2)) = N3.frac (290775980161138420032613595506063425885195675690391573450974507102575224922920824610628187656402587890625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (290775980161138420032613595506063425885195675690391573450974507102575224922920824610628187656402587890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (290775980161138420032613595506063425885195675690391573450974507102575224922920824610628187656402587890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P01AtanP4 * (q11EdgeS004G011082P01AtanDown ^ 2)) = q11EdgeS004G011082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P01AtanDown ^ 2) 4 q11EdgeS004G011082P01AtanP4 q11EdgeS004G011082P01AtanP5 q11EdgeS004G011082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_da1adeb2d2ef34a0 : q11EdgeS004G011082P01AtanP6 = N3.frac (227127768484322186455181534402376205555156912711369780911720514284426224975519412828605801454529000693582929670810699462890625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G011082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P01AtanP6_exact : (q11EdgeS004G011082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G011082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G011082P01AtanP6 = N3.frac (227127768484322186455181534402376205555156912711369780911720514284426224975519412828605801454529000693582929670810699462890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_da1adeb2d2ef34a0
  have hBridge2 : q11EdgeS004G011082P01AtanP5 = N3.frac (290775980161138420032613595506063425885195675690391573450974507102575224922920824610628187656402587890625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9af370cbba01fbae
  have hBridge3 : q11EdgeS004G011082P01AtanDown = N3.frac (-27948329375) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27948329375 : Int) * (-27948329375 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (781109114853487890625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G011082P01AtanDown * q11EdgeS004G011082P01AtanDown) = N3.frac (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P01AtanDown ^ 2) = (q11EdgeS004G011082P01AtanDown * q11EdgeS004G011082P01AtanDown) := pow_two q11EdgeS004G011082P01AtanDown
  have hBridge10 : (q11EdgeS004G011082P01AtanDown ^ 2) = N3.frac (781109114853487890625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (290775980161138420032613595506063425885195675690391573450974507102575224922920824610628187656402587890625 : Int) * (781109114853487890625 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (227127768484322186455181534402376205555156912711369780911720514284426224975519412828605801454529000693582929670810699462890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P01AtanP5 * (q11EdgeS004G011082P01AtanDown ^ 2)) = N3.frac (227127768484322186455181534402376205555156912711369780911720514284426224975519412828605801454529000693582929670810699462890625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (227127768484322186455181534402376205555156912711369780911720514284426224975519412828605801454529000693582929670810699462890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (227127768484322186455181534402376205555156912711369780911720514284426224975519412828605801454529000693582929670810699462890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P01AtanP5 * (q11EdgeS004G011082P01AtanDown ^ 2)) = q11EdgeS004G011082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P01AtanDown ^ 2) 5 q11EdgeS004G011082P01AtanP5 q11EdgeS004G011082P01AtanP6 q11EdgeS004G011082P01AtanP5_exact hBridge19
def q11EdgeS004G011082P01AtanSeries : QI := ⟨((-46689643866605676842251124338723315321908779030718243599105186865378831012069990931246805721107863227286700102256817025946053514927307814982883406576875 : Rat) / (9009 * 2 ^ 494)), ((-46689643866177800969377901806944880364054275759808690210970531802549112018101819219379589116412184797179894536272787645482497240155020046665203224085269 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS004G011082P01AtanShifted : QI := ⟨((79608109952405096883937650053090671005828886440087565652994739034669741721369982098304458087817882602745160942308990308609714148332857293228185008177046347844120590617 : Rat) / (4295825958251953125 * 2 ^ 494)), ((15921621990521824799888383301802375048112071946375805796084892632663533017771700033738876803056111653600575031572272932674072103860114067043915908492906761265327037179 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS004G011082P01AtanPositive : QI := ⟨((53104648454051628060148015549667971572356523123068154864276702302612430390533651857208363632126600875959385411202777154331510990080299215490873451012910366390074549509 : Rat) / (859165191650390625 * 2 ^ 494)), ((265523242270462167417342931418706248581378026776007496838207341917775259894300923647418657134776432719729009931038877281425188853497051004823304399230738828023682975463 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G011082P01AtanValue : QI := ⟨((1328733342615 : Rat) / 1099511627776), ((1328733342617 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_87cc7f6d0f90b936 : q11EdgeS004G011082P01AtanSeries.lo = N3.frac (-46689643866605676842251124338723315321908779030718243599105186865378831012069990931246805721107863227286700102256817025946053514927307814982883406576875) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G011082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_890c38162a309090 : q11EdgeS004G011082P01AtanSeries.hi = N3.frac (-46689643866177800969377901806944880364054275759808690210970531802549112018101819219379589116412184797179894536272787645482497240155020046665203224085269) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G011082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P01AtanSeries_exact : atser q11EdgeS004G011082P01AtanRatio = q11EdgeS004G011082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G011082P01AtanRatio q11EdgeS004G011082P01AtanDown q11EdgeS004G011082P01AtanUp q11EdgeS004G011082P01AtanH0 q11EdgeS004G011082P01AtanP6 q11EdgeS004G011082P01AtanSeries
    q11EdgeS004G011082P01AtanDown_exact q11EdgeS004G011082P01AtanUp_exact q11EdgeS004G011082P01AtanH0_exact q11EdgeS004G011082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P01AtanDown = N3.frac (-27948329375) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G011082P01AtanUp = N3.frac (-111793317499) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G011082P01AtanH0 = N3.frac (1700754723046640350780191918345136231056624144106740506962347447786032970450295939383209564224186465804520985393054593) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_150f03ea0e494c6a
  have hBridge7 : q11EdgeS004G011082P01AtanP6 = N3.frac (227127768484322186455181534402376205555156912711369780911720514284426224975519412828605801454529000693582929670810699462890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_da1adeb2d2ef34a0
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-27948329375 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27948329374 rfl
  have hBridge11 : q11EdgeS004G011082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-27948329375 : Int) * (1700754723046640350780191918345136231056624144106740506962347447786032970450295939383209564224186465804520985393054593 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (-47533253185794408010770341959622972314816635855072648846238167193914663982754512980106975245587779687721926863864653602520569375 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G011082P01AtanDown * q11EdgeS004G011082P01AtanH0) = N3.frac (-47533253185794408010770341959622972314816635855072648846238167193914663982754512980106975245587779687721926863864653602520569375) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G011082P01AtanDown) = N3.frac (27948329375) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-27948329375) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (27948329375 : Int) * (227127768484322186455181534402376205555156912711369780911720514284426224975519412828605801454529000693582929670810699462890625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (6347841683808580990669577198895503975518230126265486944342352731165536568503667861440475361087030596873859167317277751863002777099609375 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G011082P01AtanDown) * q11EdgeS004G011082P01AtanP6) = N3.frac (6347841683808580990669577198895503975518230126265486944342352731165536568503667861440475361087030596873859167317277751863002777099609375) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (6347841683808580990669577198895503975518230126265486944342352731165536568503667861440475361087030596873859167317277751863002777099609375 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (6347841683808580990669577198895503975518230126265486944342352731165536568503667861440475361087030596873859167317277751863002777099609375 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G011082P01AtanDown) * q11EdgeS004G011082P01AtanP6) / (13 : Rat)) = N3.frac (6347841683808580990669577198895503975518230126265486944342352731165536568503667861440475361087030596873859167317277751863002777099609375) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-47533253185794408010770341959622972314816635855072648846238167193914663982754512980106975245587779687721926863864653602520569375 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (6347841683808580990669577198895503975518230126265486944342352731165536568503667861440475361087030596873859167317277751863002777099609375 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (-46689643866605676842251124338723315321908779030718243599105186865378831012069990931246805721107863227286700102256817025946053514927307814982883406576875 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G011082P01AtanDown * q11EdgeS004G011082P01AtanH0) - (((-q11EdgeS004G011082P01AtanDown) * q11EdgeS004G011082P01AtanP6) / (13 : Rat))) = N3.frac (-46689643866605676842251124338723315321908779030718243599105186865378831012069990931246805721107863227286700102256817025946053514927307814982883406576875) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-47533253185794408010770341959622972314816635855072648846238167193914663982754512980106975245587779687721926863864653602520569375 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (6347841683808580990669577198895503975518230126265486944342352731165536568503667861440475361087030596873859167317277751863002777099609375 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (-46689643866596878733677365645470247287911109862208175332150182900473972511184595497562859637451906728436233477849549857140151767963225693133823347983125 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G011082P01AtanDown * q11EdgeS004G011082P01AtanH0) + (((-q11EdgeS004G011082P01AtanDown) * q11EdgeS004G011082P01AtanP6) / (13 : Rat))) = N3.frac (-46689643866596878733677365645470247287911109862208175332150182900473972511184595497562859637451906728436233477849549857140151767963225693133823347983125) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-111793317499 : Int) * 274877906944 - (-27948329375 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G011082P01AtanUp - q11EdgeS004G011082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-46689643866596878733677365645470247287911109862208175332150182900473972511184595497562859637451906728436233477849549857140151767963225693133823347983125 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (-46689643866177800969377901806944880364054275759808690210970531802549112018101819219379589116412184797179894536272787645482497240155020046665203224085269 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G011082P01AtanDown * q11EdgeS004G011082P01AtanH0) + (((-q11EdgeS004G011082P01AtanDown) * q11EdgeS004G011082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G011082P01AtanUp - q11EdgeS004G011082P01AtanDown)) = N3.frac (-46689643866177800969377901806944880364054275759808690210970531802549112018101819219379589116412184797179894536272787645482497240155020046665203224085269) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G011082P01AtanSeries.lo = N3.frac (-46689643866605676842251124338723315321908779030718243599105186865378831012069990931246805721107863227286700102256817025946053514927307814982883406576875) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_87cc7f6d0f90b936
  have hBridge53 : q11EdgeS004G011082P01AtanSeries.hi = N3.frac (-46689643866177800969377901806944880364054275759808690210970531802549112018101819219379589116412184797179894536272787645482497240155020046665203224085269) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_890c38162a309090
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-46689643866605676842251124338723315321908779030718243599105186865378831012069990931246805721107863227286700102256817025946053514927307814982883406576875 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (-46689643866605676842251124338723315321908779030718243599105186865378831012069990931246805721107863227286700102256817025946053514927307814982883406576875 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G011082P01AtanDown * q11EdgeS004G011082P01AtanH0) - (((-q11EdgeS004G011082P01AtanDown) * q11EdgeS004G011082P01AtanP6) / (13 : Rat))) = q11EdgeS004G011082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-46689643866177800969377901806944880364054275759808690210970531802549112018101819219379589116412184797179894536272787645482497240155020046665203224085269 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (-46689643866177800969377901806944880364054275759808690210970531802549112018101819219379589116412184797179894536272787645482497240155020046665203224085269 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G011082P01AtanDown * q11EdgeS004G011082P01AtanH0) + (((-q11EdgeS004G011082P01AtanDown) * q11EdgeS004G011082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G011082P01AtanUp - q11EdgeS004G011082P01AtanDown)) = q11EdgeS004G011082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_06955e71723bca12 : q11EdgeS004G011082P01AtanShifted.lo = N3.frac (79608109952405096883937650053090671005828886440087565652994739034669741721369982098304458087817882602745160942308990308609714148332857293228185008177046347844120590617) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G011082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_50b5120a07cfd5ff : q11EdgeS004G011082P01AtanShifted.hi = N3.frac (15921621990521824799888383301802375048112071946375805796084892632663533017771700033738876803056111653600575031572272932674072103860114067043915908492906761265327037179) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G011082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P01AtanShifted_exact : atanS q11EdgeS004G011082P01AtanReduced = q11EdgeS004G011082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G011082P01AtanReduced q11EdgeS004G011082P01AtanRatio q11EdgeS004G011082P01AtanIndex q11EdgeS004G011082P01AtanSeries q11EdgeS004G011082P01AtanShifted
    q11EdgeS004G011082P01AtanIndex_exact q11EdgeS004G011082P01AtanRatio_exact q11EdgeS004G011082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G011082P01AtanSeries.lo = N3.frac (-46689643866605676842251124338723315321908779030718243599105186865378831012069990931246805721107863227286700102256817025946053514927307814982883406576875) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_87cc7f6d0f90b936
  have hBridge9 : q11EdgeS004G011082P01AtanSeries.hi = N3.frac (-46689643866177800969377901806944880364054275759808690210970531802549112018101819219379589116412184797179894536272787645482497240155020046665203224085269) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_890c38162a309090
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (-46689643866605676842251124338723315321908779030718243599105186865378831012069990931246805721107863227286700102256817025946053514927307814982883406576875 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (79608109952405096883937650053090671005828886440087565652994739034669741721369982098304458087817882602745160942308990308609714148332857293228185008177046347844120590617 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G011082P01AtanSeries.lo) = N3.frac (79608109952405096883937650053090671005828886440087565652994739034669741721369982098304458087817882602745160942308990308609714148332857293228185008177046347844120590617) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (-46689643866177800969377901806944880364054275759808690210970531802549112018101819219379589116412184797179894536272787645482497240155020046665203224085269 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (15921621990521824799888383301802375048112071946375805796084892632663533017771700033738876803056111653600575031572272932674072103860114067043915908492906761265327037179 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G011082P01AtanSeries.hi) = N3.frac (15921621990521824799888383301802375048112071946375805796084892632663533017771700033738876803056111653600575031572272932674072103860114067043915908492906761265327037179) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G011082P01AtanShifted.lo = N3.frac (79608109952405096883937650053090671005828886440087565652994739034669741721369982098304458087817882602745160942308990308609714148332857293228185008177046347844120590617) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_06955e71723bca12
  have hBridge21 : q11EdgeS004G011082P01AtanShifted.hi = N3.frac (15921621990521824799888383301802375048112071946375805796084892632663533017771700033738876803056111653600575031572272932674072103860114067043915908492906761265327037179) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_50b5120a07cfd5ff
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (79608109952405096883937650053090671005828886440087565652994739034669741721369982098304458087817882602745160942308990308609714148332857293228185008177046347844120590617 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (79608109952405096883937650053090671005828886440087565652994739034669741721369982098304458087817882602745160942308990308609714148332857293228185008177046347844120590617 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G011082P01AtanSeries.lo) = q11EdgeS004G011082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (15921621990521824799888383301802375048112071946375805796084892632663533017771700033738876803056111653600575031572272932674072103860114067043915908492906761265327037179 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (15921621990521824799888383301802375048112071946375805796084892632663533017771700033738876803056111653600575031572272932674072103860114067043915908492906761265327037179 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G011082P01AtanSeries.hi) = q11EdgeS004G011082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G011082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b052200d767bbef8 : q11EdgeS004G011082P01AtanPositive.lo = N3.frac (53104648454051628060148015549667971572356523123068154864276702302612430390533651857208363632126600875959385411202777154331510990080299215490873451012910366390074549509) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G011082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e1e4a9c438290bea : q11EdgeS004G011082P01AtanPositive.hi = N3.frac (265523242270462167417342931418706248581378026776007496838207341917775259894300923647418657134776432719729009931038877281425188853497051004823304399230738828023682975463) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G011082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P01AtanPositive_exact : atanP q11EdgeS004G011082P01AtanMagnitude = q11EdgeS004G011082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G011082P01AtanMagnitude q11EdgeS004G011082P01AtanReduced q11EdgeS004G011082P01AtanShifted q11EdgeS004G011082P01AtanPositive
    q11EdgeS004G011082P01AtanReduced_exact q11EdgeS004G011082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P01AtanMagnitude = N3.frac (4938139978447023671767) (1871823266025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1871823266025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1871823266024999999999 rfl
  have hInt7 : (1 : Int) * 1871823266025000000000 < (4938139978447023671767 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3066316712422023671766 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G011082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G011082P01AtanShifted.lo = N3.frac (79608109952405096883937650053090671005828886440087565652994739034669741721369982098304458087817882602745160942308990308609714148332857293228185008177046347844120590617) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_06955e71723bca12
  have hBridge24 : q11EdgeS004G011082P01AtanShifted.hi = N3.frac (15921621990521824799888383301802375048112071946375805796084892632663533017771700033738876803056111653600575031572272932674072103860114067043915908492906761265327037179) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_50b5120a07cfd5ff
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) - (15921621990521824799888383301802375048112071946375805796084892632663533017771700033738876803056111653600575031572272932674072103860114067043915908492906761265327037179 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (53104648454051628060148015549667971572356523123068154864276702302612430390533651857208363632126600875959385411202777154331510990080299215490873451012910366390074549509 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G011082P01AtanShifted.hi) = N3.frac (53104648454051628060148015549667971572356523123068154864276702302612430390533651857208363632126600875959385411202777154331510990080299215490873451012910366390074549509) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (79608109952405096883937650053090671005828886440087565652994739034669741721369982098304458087817882602745160942308990308609714148332857293228185008177046347844120590617 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (265523242270462167417342931418706248581378026776007496838207341917775259894300923647418657134776432719729009931038877281425188853497051004823304399230738828023682975463 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G011082P01AtanShifted.lo) = N3.frac (265523242270462167417342931418706248581378026776007496838207341917775259894300923647418657134776432719729009931038877281425188853497051004823304399230738828023682975463) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G011082P01AtanPositive.lo = N3.frac (53104648454051628060148015549667971572356523123068154864276702302612430390533651857208363632126600875959385411202777154331510990080299215490873451012910366390074549509) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b052200d767bbef8
  have hBridge46 : q11EdgeS004G011082P01AtanPositive.hi = N3.frac (265523242270462167417342931418706248581378026776007496838207341917775259894300923647418657134776432719729009931038877281425188853497051004823304399230738828023682975463) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e1e4a9c438290bea
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (53104648454051628060148015549667971572356523123068154864276702302612430390533651857208363632126600875959385411202777154331510990080299215490873451012910366390074549509 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (53104648454051628060148015549667971572356523123068154864276702302612430390533651857208363632126600875959385411202777154331510990080299215490873451012910366390074549509 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G011082P01AtanShifted.hi) = q11EdgeS004G011082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (265523242270462167417342931418706248581378026776007496838207341917775259894300923647418657134776432719729009931038877281425188853497051004823304399230738828023682975463 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (265523242270462167417342931418706248581378026776007496838207341917775259894300923647418657134776432719729009931038877281425188853497051004823304399230738828023682975463 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G011082P01AtanShifted.lo) = q11EdgeS004G011082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G011082P01AtanValue_exact : atanI q11EdgeS004G011082P01AtanArgument = q11EdgeS004G011082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G011082P01AtanArgument q11EdgeS004G011082P01AtanMagnitude q11EdgeS004G011082P01AtanPositive q11EdgeS004G011082P01AtanValue
    q11EdgeS004G011082P01AtanMagnitude_exact q11EdgeS004G011082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P01AtanArgument = N3.frac (4938139978447023671767) (1871823266025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1871823266025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1871823266024999999999 rfl
  have hInt7 : (0 : Int) * 1871823266025000000000 ≤ (4938139978447023671767 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4938139978447023671767 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G011082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082P01AtanPositive.lo = N3.frac (53104648454051628060148015549667971572356523123068154864276702302612430390533651857208363632126600875959385411202777154331510990080299215490873451012910366390074549509) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b052200d767bbef8
  have hBridge10 : q11EdgeS004G011082P01AtanPositive.hi = N3.frac (265523242270462167417342931418706248581378026776007496838207341917775259894300923647418657134776432719729009931038877281425188853497051004823304399230738828023682975463) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e1e4a9c438290bea
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1328733342615 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (53104648454051628060148015549667971572356523123068154864276702302612430390533651857208363632126600875959385411202777154331510990080299215490873451012910366390074549509 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32369481544971093219482271928767352190743377030257139274943886488345646657832393726947560250926229301830540414589486684208928482597062391595794796735428900630491561984 rfl
  have hInt13 : (53104648454051628060148015549667971572356523123068154864276702302612430390533651857208363632126600875959385411202777154331510990080299215490873451012910366390074549509 : Int) * 1099511627776 < ((1328733342615 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11574007032836366175075242826243015385020874012350243690821965151130875209397713260027186127978456898448960870524188730892775912550919112036030508864571099369508438015 rfl
  have hBridge14 : (rdn q11EdgeS004G011082P01AtanPositive.lo) = N3.frac (1328733342615) 1099511627776 := root129_rdn_cert (1328733342615 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1328733342617 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (265523242270462167417342931418706248581378026776007496838207341917775259894300923647418657134776432719729009931038877281425188853497051004823304399230738828023682975463 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 166460151922265563555910180293155428479561169846130095259360349432869214982323158705742938692041618712617587232570012658173963898682936721012893767446193429902197260287 rfl
  have hInt17 : (265523242270462167417342931418706248581378026776007496838207341917775259894300923647418657134776432719729009931038877281425188853497051004823304399230738828023682975463 : Int) * 1099511627776 ≤ (1328733342617 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 53257290966771733416877393481896409399260085366906819569468908764513394353827376229130793202481812288779919192998364417334558077056970797146232760553806570097802739712 rfl
  have hBridge18 : (rup q11EdgeS004G011082P01AtanPositive.hi) = N3.frac (1328733342617) 1099511627776 := root129_rup_cert (1328733342617 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G011082P01AtanValue.lo = N3.frac (1328733342615) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G011082P01AtanValue.hi = N3.frac (1328733342617) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1328733342615 : Int) * 1099511627776 = (1328733342615 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G011082P01AtanPositive.lo) = q11EdgeS004G011082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1328733342617 : Int) * 1099511627776 = (1328733342617 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G011082P01AtanPositive.hi) = q11EdgeS004G011082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G011082P01 : EV := ⟨⟨((204720539183 : Rat) / 1099511627776), ((204720539187 : Rat) / 1099511627776)⟩, ⟨((710571468923 : Rat) / 1099511627776), ((177642867231 : Rat) / 274877906944)⟩, ⟨((1328733342615 : Rat) / 1099511627776), ((1328733342617 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G011082P01AtU_exact : edge q11EdgeS004G011082P01U q11EdgeS004G011082Y = q11EdgeS004G011082P01 := by
  refine q11Edge082_exact q11EdgeS004G011082P01U q11EdgeS004G011082Y q11EdgeS004G011082P01LogArgument q11EdgeS004G011082P01AtanArgument q11EdgeS004G011082P01LogValue q11EdgeS004G011082P01AtanValue q11EdgeS004G011082P01
    q11EdgeS004G011082P01LogArgument_exact q11EdgeS004G011082P01AtanArgument_exact q11EdgeS004G011082P01LogValue_exact q11EdgeS004G011082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P01U = N3.frac (4938139978447023671767) (2767250612248622102500) := rfl
  have hBridge5 : q11EdgeS004G011082Y = N3.frac (748729306410000000) (1106900244899448841) := rfl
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
  have hInt17 : 0 < (2767250612248622102500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2767250612248622102499 rfl
  have hInt18 : (0 : Int) * 2767250612248622102500 ≤ (4938139978447023671767 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4938139978447023671767 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G011082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1106900244899448841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1106900244899448840 rfl
  have hInt22 : (0 : Int) * 1106900244899448841 ≤ (748729306410000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 748729306410000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G011082P01LogValue.lo = N3.frac (710571468923) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G011082P01LogValue.hi = N3.frac (177642867231) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (710571468923 : Int) * (1099511627776 : Int) = (710571468923 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P01LogValue.lo) = N3.frac (710571468923) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (177642867231 : Int) * (274877906944 : Int) = (177642867231 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P01LogValue.hi) = N3.frac (177642867231) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G011082P01AtanValue.lo = N3.frac (1328733342615) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G011082P01AtanValue.hi = N3.frac (1328733342617) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((710571468923 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-388940158853 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P01LogValue.lo) - (1 : Rat)) = N3.frac (-388940158853) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2767250612248622102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3042624225137615091532866519040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4938139978447023671767 : Int) * (-388940158853 : Int) * (3042624225137615091532866519040000 : Int) = (-1920640947655535383142108311203251 : Int) * 2767250612248622102500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P01LogValue.lo) - (1 : Rat))) = N3.frac (-1920640947655535383142108311203251) (3042624225137615091532866519040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (748729306410000000 : Int) * (1328733342615 : Int) * (9508200703555047161040207872 : Int) = (7772356203281014419235546875 : Int) * 1106900244899448841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G011082Y * q11EdgeS004G011082P01AtanValue.lo) = N3.frac (7772356203281014419235546875) (9508200703555047161040207872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3042624225137615091532866519040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3042624225137615091532866519040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1920640947655535383142108311203251 : Int) * 9508200703555047161040207872 + (7772356203281014419235546875 : Int) * 3042624225137615091532866519040000) * (3042624225137615091532866519040000 : Int) = (566513037394389231013266688796749 : Int) * 3042624225137615091532866519040000 * 9508200703555047161040207872 := rfl
  have hBridge57 : ((q11EdgeS004G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P01AtanValue.lo)) = N3.frac (566513037394389231013266688796749) (3042624225137615091532866519040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((177642867231 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-97235039713 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P01LogValue.hi) - (1 : Rat)) = N3.frac (-97235039713) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2767250612248622102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (760656056284403772883216629760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4938139978447023671767 : Int) * (-97235039713 : Int) * (760656056284403772883216629760000 : Int) = (-480160236912649310790915321882871 : Int) * 2767250612248622102500 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P01LogValue.hi) - (1 : Rat))) = N3.frac (-480160236912649310790915321882871) (760656056284403772883216629760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (748729306410000000 : Int) * (1328733342617 : Int) * (9508200703555047161040207872 : Int) = (7772356203292713314648203125 : Int) * 1106900244899448841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G011082Y * q11EdgeS004G011082P01AtanValue.hi) = N3.frac (7772356203292713314648203125) (9508200703555047161040207872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (760656056284403772883216629760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (760656056284403772883216629760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-480160236912649310790915321882871 : Int) * 9508200703555047161040207872 + (7772356203292713314648203125 : Int) * 760656056284403772883216629760000) * (760656056284403772883216629760000 : Int) = (141628259350767754380940928117129 : Int) * 760656056284403772883216629760000 * 9508200703555047161040207872 := rfl
  have hBridge77 : ((q11EdgeS004G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P01AtanValue.hi)) = N3.frac (141628259350767754380940928117129) (760656056284403772883216629760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3042624225137615091532866519040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (204720539183 : Int) * 3042624225137615091532866519040000 ≤ (566513037394389231013266688796749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 400717167395427106673980262580224 rfl
  have hInt80 : (566513037394389231013266688796749 : Int) * 1099511627776 < ((204720539183 : Int)+1) * 3042624225137615091532866519040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2641907057742187984858886256459775 rfl
  have hBridge81 : (rdn ((q11EdgeS004G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P01AtanValue.lo))) = N3.frac (204720539183) 1099511627776 := root129_rdn_cert (204720539183 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (760656056284403772883216629760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((204720539187 : Int)-1) * 760656056284403772883216629760000 < (141628259350767754380940928117129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204642427535720810055779802415103 rfl
  have hInt84 : (141628259350767754380940928117129 : Int) * 1099511627776 ≤ (204720539187 : Int) * 760656056284403772883216629760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556013628748682962827436827344896 rfl
  have hBridge85 : (rup ((q11EdgeS004G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P01AtanValue.hi))) = N3.frac (204720539187) 1099511627776 := root129_rup_cert (204720539187 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G011082P01.g.lo = N3.frac (204720539183) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (204720539183 : Int) * 1099511627776 = (204720539183 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P01AtanValue.lo))) = q11EdgeS004G011082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G011082P01.g.hi = N3.frac (204720539187) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (204720539187 : Int) * 1099511627776 = (204720539187 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P01AtanValue.hi))) = q11EdgeS004G011082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G011082P01.l.lo = N3.frac (710571468923) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (710571468923 : Int) * 1099511627776 = (710571468923 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P01LogValue.lo) = q11EdgeS004G011082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G011082P01.l.hi = N3.frac (177642867231) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (177642867231 : Int) * 274877906944 = (177642867231 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P01LogValue.hi) = q11EdgeS004G011082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G011082P01.a.lo = N3.frac (1328733342615) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1328733342615 : Int) * 1099511627776 = (1328733342615 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G011082P01AtanValue.lo = q11EdgeS004G011082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G011082P01.a.hi = N3.frac (1328733342617) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1328733342617 : Int) * 1099511627776 = (1328733342617 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G011082P01AtanValue.hi = q11EdgeS004G011082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G011082P01_exact : edge (q11EdgeS004G011082X - pinnedEdge 1) q11EdgeS004G011082Y = q11EdgeS004G011082P01 := by
  rw [q11EdgeS004G011082P01U_exact]
  exact q11EdgeS004G011082P01AtU_exact

end Li2Lean.P0.Q11Data
end
