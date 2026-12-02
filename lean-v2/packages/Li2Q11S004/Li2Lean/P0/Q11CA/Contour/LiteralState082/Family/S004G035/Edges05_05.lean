/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G035.Coordinates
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
def q11EdgeS004G035082P05U : Rat := ((458295226202425477 : Rat) / 527093882947302500)
def q11EdgeS004G035082P05LogArgument : Rat := ((489587822588037429348377927738677529 : Rat) / 277827961440464629203992026506250000)
def q11EdgeS004G035082P05AtanArgument : Rat := ((458295226202425477 : Rat) / 528728009687500000)
theorem q11EdgeS004G035082P05U_exact : q11EdgeS004G035082X - pinnedEdge 5 = q11EdgeS004G035082P05U := by
  have hBridge1 : q11EdgeS004G035082X = N3.frac (1839004747562630329) (1054187765894605000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (527093882947302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1839004747562630329 : Int) * 32 - (28 : Int) * 1054187765894605000) * (527093882947302500 : Int) = (458295226202425477 : Int) * 1054187765894605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G035082X - pinnedEdge 5) = N3.frac (458295226202425477) (527093882947302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G035082P05U = N3.frac (458295226202425477) (527093882947302500) := rfl
  have hInt9 : (527093882947302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (527093882947302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (458295226202425477 : Int) * 527093882947302500 = (458295226202425477 : Int) * 527093882947302500 := rfl
  have hBridge12 : (q11EdgeS004G035082X - pinnedEdge 5) = q11EdgeS004G035082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G035082P05LogArgument_exact : q11EdgeS004G035082P05U ^ 2 + q11EdgeS004G035082Y ^ 2 = q11EdgeS004G035082P05LogArgument := by
  have hBridge1 : q11EdgeS004G035082P05U = N3.frac (458295226202425477) (527093882947302500) := rfl
  have hInt2 : (527093882947302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (527093882947302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (277827961440464629203992026506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458295226202425477 : Int) * (458295226202425477 : Int) * (277827961440464629203992026506250000 : Int) = (210034514359932335500721677738677529 : Int) * 527093882947302500 * 527093882947302500 := rfl
  have hBridge6 : (q11EdgeS004G035082P05U * q11EdgeS004G035082P05U) = N3.frac (210034514359932335500721677738677529) (277827961440464629203992026506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P05U ^ 2) = (q11EdgeS004G035082P05U * q11EdgeS004G035082P05U) := pow_two q11EdgeS004G035082P05U
  have hBridge8 : (q11EdgeS004G035082P05U ^ 2) = N3.frac (210034514359932335500721677738677529) (277827961440464629203992026506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
  have hInt10 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (44452473830474340672638724241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (211491203875000 : Int) * (211491203875000 : Int) * (44452473830474340672638724241 : Int) = (44728529316496815015625000000 : Int) * 210837553178921 * 210837553178921 := rfl
  have hBridge14 : (q11EdgeS004G035082Y * q11EdgeS004G035082Y) = N3.frac (44728529316496815015625000000) (44452473830474340672638724241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G035082Y ^ 2) = (q11EdgeS004G035082Y * q11EdgeS004G035082Y) := pow_two q11EdgeS004G035082Y
  have hBridge16 : (q11EdgeS004G035082Y ^ 2) = N3.frac (44728529316496815015625000000) (44452473830474340672638724241) := hBridge15.trans hBridge14
  have hInt17 : (277827961440464629203992026506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44452473830474340672638724241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (277827961440464629203992026506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((210034514359932335500721677738677529 : Int) * 44452473830474340672638724241 + (44728529316496815015625000000 : Int) * 277827961440464629203992026506250000) * (277827961440464629203992026506250000 : Int) = (489587822588037429348377927738677529 : Int) * 277827961440464629203992026506250000 * 44452473830474340672638724241 := rfl
  have hBridge21 : ((q11EdgeS004G035082P05U ^ 2) + (q11EdgeS004G035082Y ^ 2)) = N3.frac (489587822588037429348377927738677529) (277827961440464629203992026506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G035082P05LogArgument = N3.frac (489587822588037429348377927738677529) (277827961440464629203992026506250000) := rfl
  have hInt23 : (277827961440464629203992026506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (277827961440464629203992026506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (489587822588037429348377927738677529 : Int) * 277827961440464629203992026506250000 = (489587822588037429348377927738677529 : Int) * 277827961440464629203992026506250000 := rfl
  have hBridge26 : ((q11EdgeS004G035082P05U ^ 2) + (q11EdgeS004G035082Y ^ 2)) = q11EdgeS004G035082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G035082P05AtanArgument_exact : q11EdgeS004G035082P05U / q11EdgeS004G035082Y = q11EdgeS004G035082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G035082P05U = N3.frac (458295226202425477) (527093882947302500) := rfl
  have hBridge2 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
  have hInt3 : (527093882947302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (528728009687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211491203875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (458295226202425477 : Int) * 210837553178921 * (528728009687500000 : Int) = (458295226202425477 : Int) * 527093882947302500 * (211491203875000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G035082P05U / q11EdgeS004G035082Y) = N3.frac (458295226202425477) (528728009687500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G035082P05AtanArgument = N3.frac (458295226202425477) (528728009687500000) := rfl
  have hInt10 : (528728009687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (528728009687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (458295226202425477 : Int) * 528728009687500000 = (458295226202425477 : Int) * 528728009687500000 := rfl
  have hBridge13 : (q11EdgeS004G035082P05U / q11EdgeS004G035082Y) = q11EdgeS004G035082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G035082P05LogK : Int := 1
def q11EdgeS004G035082P05LogDown : Rat := ((968778486085 : Rat) / 1099511627776)
def q11EdgeS004G035082P05LogUp : Rat := ((484389243043 : Rat) / 549755813888)
def q11EdgeS004G035082P05LogY : Rat := ((-130733141691 : Rat) / 2068290113861)
theorem q11EdgeS004G035082P05LogK_exact : logRed q11EdgeS004G035082P05LogArgument = q11EdgeS004G035082P05LogK := by
  have hBridge1 : q11EdgeS004G035082P05LogArgument = N3.frac (489587822588037429348377927738677529) (277827961440464629203992026506250000) := rfl
  have hInt2 : (277827961440464629203992026506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6807049811727635218185098061034569 : Int) * 489587822588037429348377927738677529 + (-11995368206616567463214022291438818 : Int) * 277827961440464629203992026506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G035082P05LogArgument.num = (489587822588037429348377927738677529 : Int) ∧ q11EdgeS004G035082P05LogArgument.den = (277827961440464629203992026506250000 : Nat) := N3.canonical hInt2 (6807049811727635218185098061034569) (-11995368206616567463214022291438818) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 118 ≤ 489587822588037429348377927738677529 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (489587822588037429348377927738677529 : Nat) < 2 ^ (118 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 489587822588037429348377927738677529 = 118 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 117 ≤ 277827961440464629203992026506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (277827961440464629203992026506250000 : Nat) < 2 ^ (117 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 277827961440464629203992026506250000 = 117 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (277827961440464629203992026506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (555655922880929258407984053012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (489587822588037429348377927738677529 : Int) * 1 * (555655922880929258407984053012500000 : Int) = (489587822588037429348377927738677529 : Int) * 277827961440464629203992026506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G035082P05LogArgument / pow2z (1 : Int)) = N3.frac (489587822588037429348377927738677529) (555655922880929258407984053012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (555655922880929258407984053012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 555655922880929258407984053012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (489587822588037429348377927738677529 : Int) * 3 ≤ (4 : Int) * 555655922880929258407984053012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 753860223759604745586802428833967413 rfl
  have hBridge42 : (q11EdgeS004G035082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (555655922880929258407984053012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 555655922880929258407984053012499999 rfl
  have hInt45 : (2 : Int) * 555655922880929258407984053012500000 ≤ (489587822588037429348377927738677529 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 357451622002253771229165677191032587 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G035082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (118 : Int) - 117 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G035082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G035082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 489587822588037429348377927738677529 : Int) - (Nat.log2 277827961440464629203992026506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G035082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G035082P05LogDown_exact : rdn (q11EdgeS004G035082P05LogArgument / pow2z q11EdgeS004G035082P05LogK) = q11EdgeS004G035082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G035082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G035082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G035082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P05LogArgument = N3.frac (489587822588037429348377927738677529) (277827961440464629203992026506250000) := rfl
  have hInt10 : (277827961440464629203992026506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (555655922880929258407984053012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (489587822588037429348377927738677529 : Int) * 1 * (555655922880929258407984053012500000 : Int) = (489587822588037429348377927738677529 : Int) * 277827961440464629203992026506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P05LogArgument / pow2z q11EdgeS004G035082P05LogK) = N3.frac (489587822588037429348377927738677529) (555655922880929258407984053012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (555655922880929258407984053012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (968778486085 : Int) * 555655922880929258407984053012500000 ≤ (489587822588037429348377927738677529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 330376329581062158910899083280945504 rfl
  have hInt18 : (489587822588037429348377927738677529 : Int) * 1099511627776 < ((968778486085 : Int)+1) * 555655922880929258407984053012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225279593299867099497084969731554495 rfl
  have hBridge19 : (rdn (q11EdgeS004G035082P05LogArgument / pow2z q11EdgeS004G035082P05LogK)) = N3.frac (968778486085) 1099511627776 := root129_rdn_cert (968778486085 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G035082P05LogDown = N3.frac (968778486085) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (968778486085 : Int) * 1099511627776 = (968778486085 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G035082P05LogArgument / pow2z q11EdgeS004G035082P05LogK)) = q11EdgeS004G035082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G035082P05LogUp_exact : rup (q11EdgeS004G035082P05LogArgument / pow2z q11EdgeS004G035082P05LogK) = q11EdgeS004G035082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G035082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G035082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G035082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P05LogArgument = N3.frac (489587822588037429348377927738677529) (277827961440464629203992026506250000) := rfl
  have hInt10 : (277827961440464629203992026506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (555655922880929258407984053012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (489587822588037429348377927738677529 : Int) * 1 * (555655922880929258407984053012500000 : Int) = (489587822588037429348377927738677529 : Int) * 277827961440464629203992026506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P05LogArgument / pow2z q11EdgeS004G035082P05LogK) = N3.frac (489587822588037429348377927738677529) (555655922880929258407984053012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (555655922880929258407984053012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((968778486086 : Int)-1) * 555655922880929258407984053012500000 < (489587822588037429348377927738677529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330376329581062158910899083280945503 rfl
  have hInt18 : (489587822588037429348377927738677529 : Int) * 1099511627776 ≤ (968778486086 : Int) * 555655922880929258407984053012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 225279593299867099497084969731554496 rfl
  have hBridge19 : (rup (q11EdgeS004G035082P05LogArgument / pow2z q11EdgeS004G035082P05LogK)) = N3.frac (968778486086) 1099511627776 := root129_rup_cert (968778486086 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G035082P05LogUp = N3.frac (484389243043) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (968778486086 : Int) * 549755813888 = (484389243043 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G035082P05LogArgument / pow2z q11EdgeS004G035082P05LogK)) = q11EdgeS004G035082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G035082P05LogY_exact : logCoordinate q11EdgeS004G035082P05LogDown = q11EdgeS004G035082P05LogY := by
  have hBridge1 : q11EdgeS004G035082P05LogDown = N3.frac (968778486085) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((968778486085 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-130733141691 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G035082P05LogDown - (1 : Rat)) = N3.frac (-130733141691) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((968778486085 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2068290113861 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G035082P05LogDown + (1 : Rat)) = N3.frac (2068290113861) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-130733141691 : Int) * 1099511627776 * (2068290113861 : Int) = (-130733141691 : Int) * 1099511627776 * (2068290113861 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G035082P05LogDown - (1 : Rat)) / (q11EdgeS004G035082P05LogDown + (1 : Rat))) = N3.frac (-130733141691) (2068290113861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G035082P05LogDown = ((q11EdgeS004G035082P05LogDown - (1 : Rat)) / (q11EdgeS004G035082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G035082P05LogDown = N3.frac (-130733141691) (2068290113861) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G035082P05LogY = N3.frac (-130733141691) (2068290113861) := rfl
  have hInt23 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-130733141691 : Int) * 2068290113861 = (-130733141691 : Int) * 2068290113861 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G035082P05LogDown = q11EdgeS004G035082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G035082P05LogH0 : Rat := ((552274094060786955654995279216827623710557961226352013868349226378551392061126363192032308481229898675721591312126329071803052 : Rat) / 551537810122494047652310596090124561860379205610536511967690343237687584689728853142097915457586800046568191360926785119131385)
def q11EdgeS004G035082P05LogH1 : Rat := ((129239475075976917091683099866115601641585180479373563834489114034234750326773993489331402897702113921 : Rat) / 386788571073663317187163143151724226982226904057095271599583900297249053480891235779517771443471211555)
def q11EdgeS004G035082P05LogH2 : Rat := ((6045064377653083668350097640456264122582049036286984802688085309547417433952 : Rat) / 30139043550891444666735999850934924099570760608626685195339467900516289406985)
def q11EdgeS004G035082P05LogH3 : Rat := ((201925126122643320143178044210331317191471521858631 : Rat) / 1409082916241909813974679226783552573750639001852157)
def q11EdgeS004G035082P05LogH4 : Rat := ((47209884335074223528655860 : Rat) / 423504575514419686088404779)
def q11EdgeS004G035082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G035082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G035082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G035082P05LogP1 : Rat := ((17091154336399082339481 : Rat) / 4277823995095148344327321)
def q11EdgeS004G035082P05LogP2 : Rat := ((292107556550613156609842700992917628131349361 : Rat) / 18299778133011815765904925023163020438319987037041)
def q11EdgeS004G035082P05LogP3 : Rat := ((4992455331834952222099257344477929889191612737432563777345214421641 : Rat) / 78283230002315440692820778833597205453430547035393987520362254287055297161)
def q11EdgeS004G035082P05LogP4 : Rat := ((85326824593969663260667642094815048211988155348953875817908146165013975944124070635108321 : Rat) / 334881879717457417478063327404090239811451864984498070648990389867748098251853883791790278306035681)
def q11EdgeS004G035082P05LogP5 : Rat := ((1458333928170388478469466010582503351703565193533358666816168535465273521785117279350044344133213778238529921401 : Rat) / 1432565740577906617278728821013310550286699235352042888227767125292695025168126891278176403785939740380696600937472169140601)
def q11EdgeS004G035082P05LogP6 : Rat := ((24924610240367242906396611894347976538930998585279724683242033489192543070173960525139602277235626335534168320152975993022930129132881 : Rat) / 6128264099595420352620258022021213892021875815577527319630051052095777343888183534874255063578344855364785829749888732701140803076265416190014659921)
theorem q11EdgeS004G035082P05LogH6_exact : hsum (q11EdgeS004G035082P05LogY ^ 2) 6 0 = q11EdgeS004G035082P05LogH6 := by
  have hBridge1 : q11EdgeS004G035082P05LogY = N3.frac (-130733141691) (2068290113861) := rfl
  have hInt2 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-130733141691 : Int) * (-130733141691 : Int) * (4277823995095148344327321 : Int) = (17091154336399082339481 : Int) * 2068290113861 * 2068290113861 := rfl
  have hBridge6 : (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogY) = N3.frac (17091154336399082339481) (4277823995095148344327321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P05LogY ^ 2) = (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogY) := pow_two q11EdgeS004G035082P05LogY
  have hBridge8 : (q11EdgeS004G035082P05LogY ^ 2) = N3.frac (17091154336399082339481) (4277823995095148344327321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G035082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G035082P05LogH5_exact : hsum (q11EdgeS004G035082P05LogY ^ 2) 5 1 = q11EdgeS004G035082P05LogH5 := by
  have hBridge1 : q11EdgeS004G035082P05LogY = N3.frac (-130733141691) (2068290113861) := rfl
  have hInt2 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-130733141691 : Int) * (-130733141691 : Int) * (4277823995095148344327321 : Int) = (17091154336399082339481 : Int) * 2068290113861 * 2068290113861 := rfl
  have hBridge6 : (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogY) = N3.frac (17091154336399082339481) (4277823995095148344327321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P05LogY ^ 2) = (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogY) := pow_two q11EdgeS004G035082P05LogY
  have hBridge8 : (q11EdgeS004G035082P05LogY ^ 2) = N3.frac (17091154336399082339481) (4277823995095148344327321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17091154336399082339481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4277823995095148344327321 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G035082P05LogY ^ 2) * q11EdgeS004G035082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G035082P05LogY ^ 2) * q11EdgeS004G035082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G035082P05LogY ^ 2) * q11EdgeS004G035082P05LogH6)) = q11EdgeS004G035082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P05LogY ^ 2) 5 0 q11EdgeS004G035082P05LogH6 q11EdgeS004G035082P05LogH5 q11EdgeS004G035082P05LogH6_exact hBridge32
theorem q11EdgeS004G035082P05LogH4_exact : hsum (q11EdgeS004G035082P05LogY ^ 2) 4 2 = q11EdgeS004G035082P05LogH4 := by
  have hBridge1 : q11EdgeS004G035082P05LogY = N3.frac (-130733141691) (2068290113861) := rfl
  have hInt2 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-130733141691 : Int) * (-130733141691 : Int) * (4277823995095148344327321 : Int) = (17091154336399082339481 : Int) * 2068290113861 * 2068290113861 := rfl
  have hBridge6 : (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogY) = N3.frac (17091154336399082339481) (4277823995095148344327321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P05LogY ^ 2) = (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogY) := pow_two q11EdgeS004G035082P05LogY
  have hBridge8 : (q11EdgeS004G035082P05LogY ^ 2) = N3.frac (17091154336399082339481) (4277823995095148344327321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P05LogH4 = N3.frac (47209884335074223528655860) (423504575514419686088404779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47056063946046631787600531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17091154336399082339481 : Int) * (1 : Int) * (47056063946046631787600531 : Int) = (17091154336399082339481 : Int) * 4277823995095148344327321 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G035082P05LogY ^ 2) * q11EdgeS004G035082P05LogH5) = N3.frac (17091154336399082339481) (47056063946046631787600531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47056063946046631787600531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (423504575514419686088404779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47056063946046631787600531 + (17091154336399082339481 : Int) * 9) * (423504575514419686088404779 : Int) = (47209884335074223528655860 : Int) * 9 * 47056063946046631787600531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G035082P05LogY ^ 2) * q11EdgeS004G035082P05LogH5)) = N3.frac (47209884335074223528655860) (423504575514419686088404779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (423504575514419686088404779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (423504575514419686088404779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47209884335074223528655860 : Int) * 423504575514419686088404779 = (47209884335074223528655860 : Int) * 423504575514419686088404779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G035082P05LogY ^ 2) * q11EdgeS004G035082P05LogH5)) = q11EdgeS004G035082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P05LogY ^ 2) 4 1 q11EdgeS004G035082P05LogH5 q11EdgeS004G035082P05LogH4 q11EdgeS004G035082P05LogH5_exact hBridge32
theorem q11EdgeS004G035082P05LogH3_exact : hsum (q11EdgeS004G035082P05LogY ^ 2) 3 3 = q11EdgeS004G035082P05LogH3 := by
  have hBridge1 : q11EdgeS004G035082P05LogY = N3.frac (-130733141691) (2068290113861) := rfl
  have hInt2 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-130733141691 : Int) * (-130733141691 : Int) * (4277823995095148344327321 : Int) = (17091154336399082339481 : Int) * 2068290113861 * 2068290113861 := rfl
  have hBridge6 : (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogY) = N3.frac (17091154336399082339481) (4277823995095148344327321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P05LogY ^ 2) = (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogY) := pow_two q11EdgeS004G035082P05LogY
  have hBridge8 : (q11EdgeS004G035082P05LogY ^ 2) = N3.frac (17091154336399082339481) (4277823995095148344327321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P05LogH3 = N3.frac (201925126122643320143178044210331317191471521858631) (1409082916241909813974679226783552573750639001852157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P05LogH4 = N3.frac (47209884335074223528655860) (423504575514419686088404779) := rfl
  have hInt19 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (423504575514419686088404779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (201297559463129973424954175254793224821519857407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17091154336399082339481 : Int) * (47209884335074223528655860 : Int) * (201297559463129973424954175254793224821519857407451 : Int) = (89652379930478102603409850791156052850237778740 : Int) * 4277823995095148344327321 * 423504575514419686088404779 := rfl
  have hBridge23 : ((q11EdgeS004G035082P05LogY ^ 2) * q11EdgeS004G035082P05LogH4) = N3.frac (89652379930478102603409850791156052850237778740) (201297559463129973424954175254793224821519857407451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (201297559463129973424954175254793224821519857407451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1409082916241909813974679226783552573750639001852157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 201297559463129973424954175254793224821519857407451 + (89652379930478102603409850791156052850237778740 : Int) * 7) * (1409082916241909813974679226783552573750639001852157 : Int) = (201925126122643320143178044210331317191471521858631 : Int) * 7 * 201297559463129973424954175254793224821519857407451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G035082P05LogY ^ 2) * q11EdgeS004G035082P05LogH4)) = N3.frac (201925126122643320143178044210331317191471521858631) (1409082916241909813974679226783552573750639001852157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1409082916241909813974679226783552573750639001852157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1409082916241909813974679226783552573750639001852157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (201925126122643320143178044210331317191471521858631 : Int) * 1409082916241909813974679226783552573750639001852157 = (201925126122643320143178044210331317191471521858631 : Int) * 1409082916241909813974679226783552573750639001852157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G035082P05LogY ^ 2) * q11EdgeS004G035082P05LogH4)) = q11EdgeS004G035082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P05LogY ^ 2) 3 2 q11EdgeS004G035082P05LogH4 q11EdgeS004G035082P05LogH3 q11EdgeS004G035082P05LogH4_exact hBridge32
theorem q11EdgeS004G035082P05LogH2_exact : hsum (q11EdgeS004G035082P05LogY ^ 2) 2 4 = q11EdgeS004G035082P05LogH2 := by
  have hBridge1 : q11EdgeS004G035082P05LogY = N3.frac (-130733141691) (2068290113861) := rfl
  have hInt2 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-130733141691 : Int) * (-130733141691 : Int) * (4277823995095148344327321 : Int) = (17091154336399082339481 : Int) * 2068290113861 * 2068290113861 := rfl
  have hBridge6 : (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogY) = N3.frac (17091154336399082339481) (4277823995095148344327321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P05LogY ^ 2) = (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogY) := pow_two q11EdgeS004G035082P05LogY
  have hBridge8 : (q11EdgeS004G035082P05LogY ^ 2) = N3.frac (17091154336399082339481) (4277823995095148344327321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P05LogH2 = N3.frac (6045064377653083668350097640456264122582049036286984802688085309547417433952) (30139043550891444666735999850934924099570760608626685195339467900516289406985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P05LogH3 = N3.frac (201925126122643320143178044210331317191471521858631) (1409082916241909813974679226783552573750639001852157) := rfl
  have hInt19 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1409082916241909813974679226783552573750639001852157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6027808710178288933347199970186984819914152121725337039067893580103257881397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17091154336399082339481 : Int) * (201925126122643320143178044210331317191471521858631 : Int) * (6027808710178288933347199970186984819914152121725337039067893580103257881397 : Int) = (3451133494958947000579534053855860533579382912329552724038345888831910511 : Int) * 4277823995095148344327321 * 1409082916241909813974679226783552573750639001852157 := rfl
  have hBridge23 : ((q11EdgeS004G035082P05LogY ^ 2) * q11EdgeS004G035082P05LogH3) = N3.frac (3451133494958947000579534053855860533579382912329552724038345888831910511) (6027808710178288933347199970186984819914152121725337039067893580103257881397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6027808710178288933347199970186984819914152121725337039067893580103257881397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30139043550891444666735999850934924099570760608626685195339467900516289406985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6027808710178288933347199970186984819914152121725337039067893580103257881397 + (3451133494958947000579534053855860533579382912329552724038345888831910511 : Int) * 5) * (30139043550891444666735999850934924099570760608626685195339467900516289406985 : Int) = (6045064377653083668350097640456264122582049036286984802688085309547417433952 : Int) * 5 * 6027808710178288933347199970186984819914152121725337039067893580103257881397 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G035082P05LogY ^ 2) * q11EdgeS004G035082P05LogH3)) = N3.frac (6045064377653083668350097640456264122582049036286984802688085309547417433952) (30139043550891444666735999850934924099570760608626685195339467900516289406985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30139043550891444666735999850934924099570760608626685195339467900516289406985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30139043550891444666735999850934924099570760608626685195339467900516289406985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6045064377653083668350097640456264122582049036286984802688085309547417433952 : Int) * 30139043550891444666735999850934924099570760608626685195339467900516289406985 = (6045064377653083668350097640456264122582049036286984802688085309547417433952 : Int) * 30139043550891444666735999850934924099570760608626685195339467900516289406985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G035082P05LogY ^ 2) * q11EdgeS004G035082P05LogH3)) = q11EdgeS004G035082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P05LogY ^ 2) 2 3 q11EdgeS004G035082P05LogH3 q11EdgeS004G035082P05LogH2 q11EdgeS004G035082P05LogH3_exact hBridge32
theorem q11EdgeS004G035082P05LogH1_exact : hsum (q11EdgeS004G035082P05LogY ^ 2) 1 5 = q11EdgeS004G035082P05LogH1 := by
  have hBridge1 : q11EdgeS004G035082P05LogY = N3.frac (-130733141691) (2068290113861) := rfl
  have hInt2 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-130733141691 : Int) * (-130733141691 : Int) * (4277823995095148344327321 : Int) = (17091154336399082339481 : Int) * 2068290113861 * 2068290113861 := rfl
  have hBridge6 : (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogY) = N3.frac (17091154336399082339481) (4277823995095148344327321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P05LogY ^ 2) = (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogY) := pow_two q11EdgeS004G035082P05LogY
  have hBridge8 : (q11EdgeS004G035082P05LogY ^ 2) = N3.frac (17091154336399082339481) (4277823995095148344327321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P05LogH1 = N3.frac (129239475075976917091683099866115601641585180479373563834489114034234750326773993489331402897702113921) (386788571073663317187163143151724226982226904057095271599583900297249053480891235779517771443471211555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P05LogH2 = N3.frac (6045064377653083668350097640456264122582049036286984802688085309547417433952) (30139043550891444666735999850934924099570760608626685195339467900516289406985) := rfl
  have hInt19 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30139043550891444666735999850934924099570760608626685195339467900516289406985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128929523691221105729054381050574742327408968019031757199861300099083017826963745259839257147823737185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17091154336399082339481 : Int) * (6045064377653083668350097640456264122582049036286984802688085309547417433952 : Int) * (128929523691221105729054381050574742327408968019031757199861300099083017826963745259839257147823737185 : Int) = (103317128251937120876239605180286438058737486780602211542604645050577499936749409830715249959458912 : Int) * 4277823995095148344327321 * 30139043550891444666735999850934924099570760608626685195339467900516289406985 := rfl
  have hBridge23 : ((q11EdgeS004G035082P05LogY ^ 2) * q11EdgeS004G035082P05LogH2) = N3.frac (103317128251937120876239605180286438058737486780602211542604645050577499936749409830715249959458912) (128929523691221105729054381050574742327408968019031757199861300099083017826963745259839257147823737185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128929523691221105729054381050574742327408968019031757199861300099083017826963745259839257147823737185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (386788571073663317187163143151724226982226904057095271599583900297249053480891235779517771443471211555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 128929523691221105729054381050574742327408968019031757199861300099083017826963745259839257147823737185 + (103317128251937120876239605180286438058737486780602211542604645050577499936749409830715249959458912 : Int) * 3) * (386788571073663317187163143151724226982226904057095271599583900297249053480891235779517771443471211555 : Int) = (129239475075976917091683099866115601641585180479373563834489114034234750326773993489331402897702113921 : Int) * 3 * 128929523691221105729054381050574742327408968019031757199861300099083017826963745259839257147823737185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G035082P05LogY ^ 2) * q11EdgeS004G035082P05LogH2)) = N3.frac (129239475075976917091683099866115601641585180479373563834489114034234750326773993489331402897702113921) (386788571073663317187163143151724226982226904057095271599583900297249053480891235779517771443471211555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (386788571073663317187163143151724226982226904057095271599583900297249053480891235779517771443471211555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (386788571073663317187163143151724226982226904057095271599583900297249053480891235779517771443471211555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (129239475075976917091683099866115601641585180479373563834489114034234750326773993489331402897702113921 : Int) * 386788571073663317187163143151724226982226904057095271599583900297249053480891235779517771443471211555 = (129239475075976917091683099866115601641585180479373563834489114034234750326773993489331402897702113921 : Int) * 386788571073663317187163143151724226982226904057095271599583900297249053480891235779517771443471211555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G035082P05LogY ^ 2) * q11EdgeS004G035082P05LogH2)) = q11EdgeS004G035082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P05LogY ^ 2) 1 4 q11EdgeS004G035082P05LogH2 q11EdgeS004G035082P05LogH1 q11EdgeS004G035082P05LogH2_exact hBridge32
theorem q11EdgeS004G035082P05LogH0_exact : hsum (q11EdgeS004G035082P05LogY ^ 2) 0 6 = q11EdgeS004G035082P05LogH0 := by
  have hBridge1 : q11EdgeS004G035082P05LogY = N3.frac (-130733141691) (2068290113861) := rfl
  have hInt2 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-130733141691 : Int) * (-130733141691 : Int) * (4277823995095148344327321 : Int) = (17091154336399082339481 : Int) * 2068290113861 * 2068290113861 := rfl
  have hBridge6 : (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogY) = N3.frac (17091154336399082339481) (4277823995095148344327321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P05LogY ^ 2) = (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogY) := pow_two q11EdgeS004G035082P05LogY
  have hBridge8 : (q11EdgeS004G035082P05LogY ^ 2) = N3.frac (17091154336399082339481) (4277823995095148344327321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P05LogH0 = N3.frac (552274094060786955654995279216827623710557961226352013868349226378551392061126363192032308481229898675721591312126329071803052) (551537810122494047652310596090124561860379205610536511967690343237687584689728853142097915457586800046568191360926785119131385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P05LogH1 = N3.frac (129239475075976917091683099866115601641585180479373563834489114034234750326773993489331402897702113921) (386788571073663317187163143151724226982226904057095271599583900297249053480891235779517771443471211555) := rfl
  have hInt19 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (386788571073663317187163143151724226982226904057095271599583900297249053480891235779517771443471211555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (551537810122494047652310596090124561860379205610536511967690343237687584689728853142097915457586800046568191360926785119131385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17091154336399082339481 : Int) * (129239475075976917091683099866115601641585180479373563834489114034234750326773993489331402897702113921 : Int) * (551537810122494047652310596090124561860379205610536511967690343237687584689728853142097915457586800046568191360926785119131385 : Int) = (736283938292908002684683126703061850178755615815501900658883140863807371397510049934393023643098629153399951199543952671667 : Int) * 4277823995095148344327321 * 386788571073663317187163143151724226982226904057095271599583900297249053480891235779517771443471211555 := rfl
  have hBridge23 : ((q11EdgeS004G035082P05LogY ^ 2) * q11EdgeS004G035082P05LogH1) = N3.frac (736283938292908002684683126703061850178755615815501900658883140863807371397510049934393023643098629153399951199543952671667) (551537810122494047652310596090124561860379205610536511967690343237687584689728853142097915457586800046568191360926785119131385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (551537810122494047652310596090124561860379205610536511967690343237687584689728853142097915457586800046568191360926785119131385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (551537810122494047652310596090124561860379205610536511967690343237687584689728853142097915457586800046568191360926785119131385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 551537810122494047652310596090124561860379205610536511967690343237687584689728853142097915457586800046568191360926785119131385 + (736283938292908002684683126703061850178755615815501900658883140863807371397510049934393023643098629153399951199543952671667 : Int) * 1) * (551537810122494047652310596090124561860379205610536511967690343237687584689728853142097915457586800046568191360926785119131385 : Int) = (552274094060786955654995279216827623710557961226352013868349226378551392061126363192032308481229898675721591312126329071803052 : Int) * 1 * 551537810122494047652310596090124561860379205610536511967690343237687584689728853142097915457586800046568191360926785119131385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G035082P05LogY ^ 2) * q11EdgeS004G035082P05LogH1)) = N3.frac (552274094060786955654995279216827623710557961226352013868349226378551392061126363192032308481229898675721591312126329071803052) (551537810122494047652310596090124561860379205610536511967690343237687584689728853142097915457586800046568191360926785119131385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (551537810122494047652310596090124561860379205610536511967690343237687584689728853142097915457586800046568191360926785119131385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (551537810122494047652310596090124561860379205610536511967690343237687584689728853142097915457586800046568191360926785119131385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (552274094060786955654995279216827623710557961226352013868349226378551392061126363192032308481229898675721591312126329071803052 : Int) * 551537810122494047652310596090124561860379205610536511967690343237687584689728853142097915457586800046568191360926785119131385 = (552274094060786955654995279216827623710557961226352013868349226378551392061126363192032308481229898675721591312126329071803052 : Int) * 551537810122494047652310596090124561860379205610536511967690343237687584689728853142097915457586800046568191360926785119131385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G035082P05LogY ^ 2) * q11EdgeS004G035082P05LogH1)) = q11EdgeS004G035082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P05LogY ^ 2) 0 5 q11EdgeS004G035082P05LogH1 q11EdgeS004G035082P05LogH0 q11EdgeS004G035082P05LogH1_exact hBridge32
theorem q11EdgeS004G035082P05LogP0_exact : (q11EdgeS004G035082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G035082P05LogP0 := by
  have hBridge1 : q11EdgeS004G035082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G035082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G035082P05LogP1_exact : (q11EdgeS004G035082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G035082P05LogP1 := by
  have hBridge1 : q11EdgeS004G035082P05LogP1 = N3.frac (17091154336399082339481) (4277823995095148344327321) := rfl
  have hBridge2 : q11EdgeS004G035082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G035082P05LogY = N3.frac (-130733141691) (2068290113861) := rfl
  have hInt4 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-130733141691 : Int) * (-130733141691 : Int) * (4277823995095148344327321 : Int) = (17091154336399082339481 : Int) * 2068290113861 * 2068290113861 := rfl
  have hBridge8 : (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogY) = N3.frac (17091154336399082339481) (4277823995095148344327321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P05LogY ^ 2) = (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogY) := pow_two q11EdgeS004G035082P05LogY
  have hBridge10 : (q11EdgeS004G035082P05LogY ^ 2) = N3.frac (17091154336399082339481) (4277823995095148344327321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (17091154336399082339481 : Int) * (4277823995095148344327321 : Int) = (17091154336399082339481 : Int) * 1 * 4277823995095148344327321 := rfl
  have hBridge15 : (q11EdgeS004G035082P05LogP0 * (q11EdgeS004G035082P05LogY ^ 2)) = N3.frac (17091154336399082339481) (4277823995095148344327321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17091154336399082339481 : Int) * 4277823995095148344327321 = (17091154336399082339481 : Int) * 4277823995095148344327321 := rfl
  have hBridge19 : (q11EdgeS004G035082P05LogP0 * (q11EdgeS004G035082P05LogY ^ 2)) = q11EdgeS004G035082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P05LogY ^ 2) 0 q11EdgeS004G035082P05LogP0 q11EdgeS004G035082P05LogP1 q11EdgeS004G035082P05LogP0_exact hBridge19
theorem q11EdgeS004G035082P05LogP2_exact : (q11EdgeS004G035082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G035082P05LogP2 := by
  have hBridge1 : q11EdgeS004G035082P05LogP2 = N3.frac (292107556550613156609842700992917628131349361) (18299778133011815765904925023163020438319987037041) := rfl
  have hBridge2 : q11EdgeS004G035082P05LogP1 = N3.frac (17091154336399082339481) (4277823995095148344327321) := rfl
  have hBridge3 : q11EdgeS004G035082P05LogY = N3.frac (-130733141691) (2068290113861) := rfl
  have hInt4 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-130733141691 : Int) * (-130733141691 : Int) * (4277823995095148344327321 : Int) = (17091154336399082339481 : Int) * 2068290113861 * 2068290113861 := rfl
  have hBridge8 : (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogY) = N3.frac (17091154336399082339481) (4277823995095148344327321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P05LogY ^ 2) = (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogY) := pow_two q11EdgeS004G035082P05LogY
  have hBridge10 : (q11EdgeS004G035082P05LogY ^ 2) = N3.frac (17091154336399082339481) (4277823995095148344327321) := hBridge9.trans hBridge8
  have hInt11 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18299778133011815765904925023163020438319987037041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17091154336399082339481 : Int) * (17091154336399082339481 : Int) * (18299778133011815765904925023163020438319987037041 : Int) = (292107556550613156609842700992917628131349361 : Int) * 4277823995095148344327321 * 4277823995095148344327321 := rfl
  have hBridge15 : (q11EdgeS004G035082P05LogP1 * (q11EdgeS004G035082P05LogY ^ 2)) = N3.frac (292107556550613156609842700992917628131349361) (18299778133011815765904925023163020438319987037041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18299778133011815765904925023163020438319987037041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18299778133011815765904925023163020438319987037041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (292107556550613156609842700992917628131349361 : Int) * 18299778133011815765904925023163020438319987037041 = (292107556550613156609842700992917628131349361 : Int) * 18299778133011815765904925023163020438319987037041 := rfl
  have hBridge19 : (q11EdgeS004G035082P05LogP1 * (q11EdgeS004G035082P05LogY ^ 2)) = q11EdgeS004G035082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P05LogY ^ 2) 1 q11EdgeS004G035082P05LogP1 q11EdgeS004G035082P05LogP2 q11EdgeS004G035082P05LogP1_exact hBridge19
theorem q11EdgeS004G035082P05LogP3_exact : (q11EdgeS004G035082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G035082P05LogP3 := by
  have hBridge1 : q11EdgeS004G035082P05LogP3 = N3.frac (4992455331834952222099257344477929889191612737432563777345214421641) (78283230002315440692820778833597205453430547035393987520362254287055297161) := rfl
  have hBridge2 : q11EdgeS004G035082P05LogP2 = N3.frac (292107556550613156609842700992917628131349361) (18299778133011815765904925023163020438319987037041) := rfl
  have hBridge3 : q11EdgeS004G035082P05LogY = N3.frac (-130733141691) (2068290113861) := rfl
  have hInt4 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-130733141691 : Int) * (-130733141691 : Int) * (4277823995095148344327321 : Int) = (17091154336399082339481 : Int) * 2068290113861 * 2068290113861 := rfl
  have hBridge8 : (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogY) = N3.frac (17091154336399082339481) (4277823995095148344327321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P05LogY ^ 2) = (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogY) := pow_two q11EdgeS004G035082P05LogY
  have hBridge10 : (q11EdgeS004G035082P05LogY ^ 2) = N3.frac (17091154336399082339481) (4277823995095148344327321) := hBridge9.trans hBridge8
  have hInt11 : (18299778133011815765904925023163020438319987037041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (78283230002315440692820778833597205453430547035393987520362254287055297161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (292107556550613156609842700992917628131349361 : Int) * (17091154336399082339481 : Int) * (78283230002315440692820778833597205453430547035393987520362254287055297161 : Int) = (4992455331834952222099257344477929889191612737432563777345214421641 : Int) * 18299778133011815765904925023163020438319987037041 * 4277823995095148344327321 := rfl
  have hBridge15 : (q11EdgeS004G035082P05LogP2 * (q11EdgeS004G035082P05LogY ^ 2)) = N3.frac (4992455331834952222099257344477929889191612737432563777345214421641) (78283230002315440692820778833597205453430547035393987520362254287055297161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (78283230002315440692820778833597205453430547035393987520362254287055297161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (78283230002315440692820778833597205453430547035393987520362254287055297161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4992455331834952222099257344477929889191612737432563777345214421641 : Int) * 78283230002315440692820778833597205453430547035393987520362254287055297161 = (4992455331834952222099257344477929889191612737432563777345214421641 : Int) * 78283230002315440692820778833597205453430547035393987520362254287055297161 := rfl
  have hBridge19 : (q11EdgeS004G035082P05LogP2 * (q11EdgeS004G035082P05LogY ^ 2)) = q11EdgeS004G035082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P05LogY ^ 2) 2 q11EdgeS004G035082P05LogP2 q11EdgeS004G035082P05LogP3 q11EdgeS004G035082P05LogP2_exact hBridge19
theorem q11EdgeS004G035082P05LogP4_exact : (q11EdgeS004G035082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G035082P05LogP4 := by
  have hBridge1 : q11EdgeS004G035082P05LogP4 = N3.frac (85326824593969663260667642094815048211988155348953875817908146165013975944124070635108321) (334881879717457417478063327404090239811451864984498070648990389867748098251853883791790278306035681) := rfl
  have hBridge2 : q11EdgeS004G035082P05LogP3 = N3.frac (4992455331834952222099257344477929889191612737432563777345214421641) (78283230002315440692820778833597205453430547035393987520362254287055297161) := rfl
  have hBridge3 : q11EdgeS004G035082P05LogY = N3.frac (-130733141691) (2068290113861) := rfl
  have hInt4 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-130733141691 : Int) * (-130733141691 : Int) * (4277823995095148344327321 : Int) = (17091154336399082339481 : Int) * 2068290113861 * 2068290113861 := rfl
  have hBridge8 : (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogY) = N3.frac (17091154336399082339481) (4277823995095148344327321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P05LogY ^ 2) = (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogY) := pow_two q11EdgeS004G035082P05LogY
  have hBridge10 : (q11EdgeS004G035082P05LogY ^ 2) = N3.frac (17091154336399082339481) (4277823995095148344327321) := hBridge9.trans hBridge8
  have hInt11 : (78283230002315440692820778833597205453430547035393987520362254287055297161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (334881879717457417478063327404090239811451864984498070648990389867748098251853883791790278306035681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4992455331834952222099257344477929889191612737432563777345214421641 : Int) * (17091154336399082339481 : Int) * (334881879717457417478063327404090239811451864984498070648990389867748098251853883791790278306035681 : Int) = (85326824593969663260667642094815048211988155348953875817908146165013975944124070635108321 : Int) * 78283230002315440692820778833597205453430547035393987520362254287055297161 * 4277823995095148344327321 := rfl
  have hBridge15 : (q11EdgeS004G035082P05LogP3 * (q11EdgeS004G035082P05LogY ^ 2)) = N3.frac (85326824593969663260667642094815048211988155348953875817908146165013975944124070635108321) (334881879717457417478063327404090239811451864984498070648990389867748098251853883791790278306035681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (334881879717457417478063327404090239811451864984498070648990389867748098251853883791790278306035681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (334881879717457417478063327404090239811451864984498070648990389867748098251853883791790278306035681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85326824593969663260667642094815048211988155348953875817908146165013975944124070635108321 : Int) * 334881879717457417478063327404090239811451864984498070648990389867748098251853883791790278306035681 = (85326824593969663260667642094815048211988155348953875817908146165013975944124070635108321 : Int) * 334881879717457417478063327404090239811451864984498070648990389867748098251853883791790278306035681 := rfl
  have hBridge19 : (q11EdgeS004G035082P05LogP3 * (q11EdgeS004G035082P05LogY ^ 2)) = q11EdgeS004G035082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P05LogY ^ 2) 3 q11EdgeS004G035082P05LogP3 q11EdgeS004G035082P05LogP4 q11EdgeS004G035082P05LogP3_exact hBridge19
theorem q11EdgeS004G035082P05LogP5_exact : (q11EdgeS004G035082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G035082P05LogP5 := by
  have hBridge1 : q11EdgeS004G035082P05LogP5 = N3.frac (1458333928170388478469466010582503351703565193533358666816168535465273521785117279350044344133213778238529921401) (1432565740577906617278728821013310550286699235352042888227767125292695025168126891278176403785939740380696600937472169140601) := rfl
  have hBridge2 : q11EdgeS004G035082P05LogP4 = N3.frac (85326824593969663260667642094815048211988155348953875817908146165013975944124070635108321) (334881879717457417478063327404090239811451864984498070648990389867748098251853883791790278306035681) := rfl
  have hBridge3 : q11EdgeS004G035082P05LogY = N3.frac (-130733141691) (2068290113861) := rfl
  have hInt4 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-130733141691 : Int) * (-130733141691 : Int) * (4277823995095148344327321 : Int) = (17091154336399082339481 : Int) * 2068290113861 * 2068290113861 := rfl
  have hBridge8 : (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogY) = N3.frac (17091154336399082339481) (4277823995095148344327321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P05LogY ^ 2) = (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogY) := pow_two q11EdgeS004G035082P05LogY
  have hBridge10 : (q11EdgeS004G035082P05LogY ^ 2) = N3.frac (17091154336399082339481) (4277823995095148344327321) := hBridge9.trans hBridge8
  have hInt11 : (334881879717457417478063327404090239811451864984498070648990389867748098251853883791790278306035681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1432565740577906617278728821013310550286699235352042888227767125292695025168126891278176403785939740380696600937472169140601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85326824593969663260667642094815048211988155348953875817908146165013975944124070635108321 : Int) * (17091154336399082339481 : Int) * (1432565740577906617278728821013310550286699235352042888227767125292695025168126891278176403785939740380696600937472169140601 : Int) = (1458333928170388478469466010582503351703565193533358666816168535465273521785117279350044344133213778238529921401 : Int) * 334881879717457417478063327404090239811451864984498070648990389867748098251853883791790278306035681 * 4277823995095148344327321 := rfl
  have hBridge15 : (q11EdgeS004G035082P05LogP4 * (q11EdgeS004G035082P05LogY ^ 2)) = N3.frac (1458333928170388478469466010582503351703565193533358666816168535465273521785117279350044344133213778238529921401) (1432565740577906617278728821013310550286699235352042888227767125292695025168126891278176403785939740380696600937472169140601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1432565740577906617278728821013310550286699235352042888227767125292695025168126891278176403785939740380696600937472169140601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1432565740577906617278728821013310550286699235352042888227767125292695025168126891278176403785939740380696600937472169140601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1458333928170388478469466010582503351703565193533358666816168535465273521785117279350044344133213778238529921401 : Int) * 1432565740577906617278728821013310550286699235352042888227767125292695025168126891278176403785939740380696600937472169140601 = (1458333928170388478469466010582503351703565193533358666816168535465273521785117279350044344133213778238529921401 : Int) * 1432565740577906617278728821013310550286699235352042888227767125292695025168126891278176403785939740380696600937472169140601 := rfl
  have hBridge19 : (q11EdgeS004G035082P05LogP4 * (q11EdgeS004G035082P05LogY ^ 2)) = q11EdgeS004G035082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P05LogY ^ 2) 4 q11EdgeS004G035082P05LogP4 q11EdgeS004G035082P05LogP5 q11EdgeS004G035082P05LogP4_exact hBridge19
theorem q11EdgeS004G035082P05LogP6_exact : (q11EdgeS004G035082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G035082P05LogP6 := by
  have hBridge1 : q11EdgeS004G035082P05LogP6 = N3.frac (24924610240367242906396611894347976538930998585279724683242033489192543070173960525139602277235626335534168320152975993022930129132881) (6128264099595420352620258022021213892021875815577527319630051052095777343888183534874255063578344855364785829749888732701140803076265416190014659921) := rfl
  have hBridge2 : q11EdgeS004G035082P05LogP5 = N3.frac (1458333928170388478469466010582503351703565193533358666816168535465273521785117279350044344133213778238529921401) (1432565740577906617278728821013310550286699235352042888227767125292695025168126891278176403785939740380696600937472169140601) := rfl
  have hBridge3 : q11EdgeS004G035082P05LogY = N3.frac (-130733141691) (2068290113861) := rfl
  have hInt4 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-130733141691 : Int) * (-130733141691 : Int) * (4277823995095148344327321 : Int) = (17091154336399082339481 : Int) * 2068290113861 * 2068290113861 := rfl
  have hBridge8 : (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogY) = N3.frac (17091154336399082339481) (4277823995095148344327321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P05LogY ^ 2) = (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogY) := pow_two q11EdgeS004G035082P05LogY
  have hBridge10 : (q11EdgeS004G035082P05LogY ^ 2) = N3.frac (17091154336399082339481) (4277823995095148344327321) := hBridge9.trans hBridge8
  have hInt11 : (1432565740577906617278728821013310550286699235352042888227767125292695025168126891278176403785939740380696600937472169140601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6128264099595420352620258022021213892021875815577527319630051052095777343888183534874255063578344855364785829749888732701140803076265416190014659921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1458333928170388478469466010582503351703565193533358666816168535465273521785117279350044344133213778238529921401 : Int) * (17091154336399082339481 : Int) * (6128264099595420352620258022021213892021875815577527319630051052095777343888183534874255063578344855364785829749888732701140803076265416190014659921 : Int) = (24924610240367242906396611894347976538930998585279724683242033489192543070173960525139602277235626335534168320152975993022930129132881 : Int) * 1432565740577906617278728821013310550286699235352042888227767125292695025168126891278176403785939740380696600937472169140601 * 4277823995095148344327321 := rfl
  have hBridge15 : (q11EdgeS004G035082P05LogP5 * (q11EdgeS004G035082P05LogY ^ 2)) = N3.frac (24924610240367242906396611894347976538930998585279724683242033489192543070173960525139602277235626335534168320152975993022930129132881) (6128264099595420352620258022021213892021875815577527319630051052095777343888183534874255063578344855364785829749888732701140803076265416190014659921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6128264099595420352620258022021213892021875815577527319630051052095777343888183534874255063578344855364785829749888732701140803076265416190014659921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6128264099595420352620258022021213892021875815577527319630051052095777343888183534874255063578344855364785829749888732701140803076265416190014659921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24924610240367242906396611894347976538930998585279724683242033489192543070173960525139602277235626335534168320152975993022930129132881 : Int) * 6128264099595420352620258022021213892021875815577527319630051052095777343888183534874255063578344855364785829749888732701140803076265416190014659921 = (24924610240367242906396611894347976538930998585279724683242033489192543070173960525139602277235626335534168320152975993022930129132881 : Int) * 6128264099595420352620258022021213892021875815577527319630051052095777343888183534874255063578344855364785829749888732701140803076265416190014659921 := rfl
  have hBridge19 : (q11EdgeS004G035082P05LogP5 * (q11EdgeS004G035082P05LogY ^ 2)) = q11EdgeS004G035082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P05LogY ^ 2) 5 q11EdgeS004G035082P05LogP5 q11EdgeS004G035082P05LogP6 q11EdgeS004G035082P05LogP5_exact hBridge19
def q11EdgeS004G035082P05LogPositive : QI := ⟨((622941265331 : Rat) / 1099511627776), ((622941265333 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G035082P05LogPositive_exact : logPos q11EdgeS004G035082P05LogArgument q11EdgeS004G035082P05LogK = q11EdgeS004G035082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G035082P05LogArgument q11EdgeS004G035082P05LogK q11EdgeS004G035082P05LogDown q11EdgeS004G035082P05LogUp q11EdgeS004G035082P05LogY q11EdgeS004G035082P05LogH0 q11EdgeS004G035082P05LogP6 q11EdgeS004G035082P05LogPositive
    q11EdgeS004G035082P05LogDown_exact q11EdgeS004G035082P05LogUp_exact q11EdgeS004G035082P05LogY_exact q11EdgeS004G035082P05LogH0_exact q11EdgeS004G035082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P05LogDown = N3.frac (968778486085) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G035082P05LogUp = N3.frac (484389243043) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G035082P05LogY = N3.frac (-130733141691) (2068290113861) := rfl
  have hBridge7 : q11EdgeS004G035082P05LogH0 = N3.frac (552274094060786955654995279216827623710557961226352013868349226378551392061126363192032308481229898675721591312126329071803052) (551537810122494047652310596090124561860379205610536511967690343237687584689728853142097915457586800046568191360926785119131385) := rfl
  have hBridge8 : q11EdgeS004G035082P05LogP6 = N3.frac (24924610240367242906396611894347976538930998585279724683242033489192543070173960525139602277235626335534168320152975993022930129132881) (6128264099595420352620258022021213892021875815577527319630051052095777343888183534874255063578344855364785829749888732701140803076265416190014659921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (968778486085 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 968778486084 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G035082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2068290113861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2068290113860 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-130733141691 : Int) * 1 < (0 : Int) * 2068290113861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130733141690 rfl
  have hBridge16 : q11EdgeS004G035082P05LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G035082P05LogY) = N3.frac (130733141691) (2068290113861) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-130733141691) (2068290113861))
  have hInt18 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (551537810122494047652310596090124561860379205610536511967690343237687584689728853142097915457586800046568191360926785119131385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1140740200096899812176092242526980511467876445156853292358952049168267025924265370022486645174182954584607164612192096940532932731068627485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-130733141691 : Int) * (552274094060786955654995279216827623710557961226352013868349226378551392061126363192032308481229898675721591312126329071803052 : Int) * (1140740200096899812176092242526980511467876445156853292358952049168267025924265370022486645174182954584607164612192096940532932731068627485 : Int) = (-72200527391117522640609031549789633242075205117672761952094096432417393941652525372239486826926449357518684058676205985035720909962240932 : Int) * 2068290113861 * 551537810122494047652310596090124561860379205610536511967690343237687584689728853142097915457586800046568191360926785119131385 := rfl
  have hBridge22 : (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogH0) = N3.frac (-72200527391117522640609031549789633242075205117672761952094096432417393941652525372239486826926449357518684058676205985035720909962240932) (1140740200096899812176092242526980511467876445156853292358952049168267025924265370022486645174182954584607164612192096940532932731068627485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1140740200096899812176092242526980511467876445156853292358952049168267025924265370022486645174182954584607164612192096940532932731068627485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1140740200096899812176092242526980511467876445156853292358952049168267025924265370022486645174182954584607164612192096940532932731068627485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-72200527391117522640609031549789633242075205117672761952094096432417393941652525372239486826926449357518684058676205985035720909962240932 : Int) * (1140740200096899812176092242526980511467876445156853292358952049168267025924265370022486645174182954584607164612192096940532932731068627485 : Int) = (-144401054782235045281218063099579266484150410235345523904188192864834787883305050744478973653852898715037368117352411970071441819924481864 : Int) * 1 * 1140740200096899812176092242526980511467876445156853292358952049168267025924265370022486645174182954584607164612192096940532932731068627485 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogH0)) = N3.frac (-144401054782235045281218063099579266484150410235345523904188192864834787883305050744478973653852898715037368117352411970071441819924481864) (1140740200096899812176092242526980511467876445156853292358952049168267025924265370022486645174182954584607164612192096940532932731068627485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6128264099595420352620258022021213892021875815577527319630051052095777343888183534874255063578344855364785829749888732701140803076265416190014659921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12675028052322490605155110234061455126087360490103646217390476430936418165267795275797538469766010674996356460503276728110523505679201976718301973779264283264981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (130733141691 : Int) * (24924610240367242906396611894347976538930998585279724683242033489192543070173960525139602277235626335534168320152975993022930129132881 : Int) * (12675028052322490605155110234061455126087360490103646217390476430936418165267795275797538469766010674996356460503276728110523505679201976718301973779264283264981 : Int) = (3258472602146880334756962913026129938923210015721494793883750857389575850373672537351716392065231401516519535170402461291188151983921858740041771 : Int) * 2068290113861 * 6128264099595420352620258022021213892021875815577527319630051052095777343888183534874255063578344855364785829749888732701140803076265416190014659921 := rfl
  have hBridge32 : ((-q11EdgeS004G035082P05LogY) * q11EdgeS004G035082P05LogP6) = N3.frac (3258472602146880334756962913026129938923210015721494793883750857389575850373672537351716392065231401516519535170402461291188151983921858740041771) (12675028052322490605155110234061455126087360490103646217390476430936418165267795275797538469766010674996356460503276728110523505679201976718301973779264283264981) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2068290113861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-130733141691 : Int) * (-130733141691 : Int) * (4277823995095148344327321 : Int) = (17091154336399082339481 : Int) * 2068290113861 * 2068290113861 := rfl
  have hBridge37 : (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogY) = N3.frac (17091154336399082339481) (4277823995095148344327321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G035082P05LogY ^ 2) = (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogY) := pow_two q11EdgeS004G035082P05LogY
  have hBridge39 : (q11EdgeS004G035082P05LogY ^ 2) = N3.frac (17091154336399082339481) (4277823995095148344327321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4277823995095148344327321 - (17091154336399082339481 : Int) * 1) * (4277823995095148344327321 : Int) = (4260732840758749261987840 : Int) * 1 * 4277823995095148344327321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G035082P05LogY ^ 2)) = N3.frac (4260732840758749261987840) (4277823995095148344327321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (12675028052322490605155110234061455126087360490103646217390476430936418165267795275797538469766010674996356460503276728110523505679201976718301973779264283264981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4277823995095148344327321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (12624387619030046745121796729213820136613994731007193455237414535384539671712660461689988254328697229345865052990090570921186078501175465238086214321004861194240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4260732840758749261987840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3258472602146880334756962913026129938923210015721494793883750857389575850373672537351716392065231401516519535170402461291188151983921858740041771 : Int) * 4277823995095148344327321 * (12624387619030046745121796729213820136613994731007193455237414535384539671712660461689988254328697229345865052990090570921186078501175465238086214321004861194240 : Int) = (3258472602146880334756962913026129938923210015721494793883750857389575850373672537351716392065231401516519535170402461291188151983921858740041771 : Int) * 12675028052322490605155110234061455126087360490103646217390476430936418165267795275797538469766010674996356460503276728110523505679201976718301973779264283264981 * (4260732840758749261987840 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G035082P05LogY) * q11EdgeS004G035082P05LogP6) / ((1 : Rat) - (q11EdgeS004G035082P05LogY ^ 2))) = N3.frac (3258472602146880334756962913026129938923210015721494793883750857389575850373672537351716392065231401516519535170402461291188151983921858740041771) (12624387619030046745121796729213820136613994731007193455237414535384539671712660461689988254328697229345865052990090570921186078501175465238086214321004861194240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (12624387619030046745121796729213820136613994731007193455237414535384539671712660461689988254328697229345865052990090570921186078501175465238086214321004861194240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (6312193809515023372560898364606910068306997365503596727618707267692269835856330230844994127164348614672932526495045285460593039250587732619043107160502430597120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3258472602146880334756962913026129938923210015721494793883750857389575850373672537351716392065231401516519535170402461291188151983921858740041771 : Int) * (6312193809515023372560898364606910068306997365503596727618707267692269835856330230844994127164348614672932526495045285460593039250587732619043107160502430597120 : Int) = (3258472602146880334756962913026129938923210015721494793883750857389575850373672537351716392065231401516519535170402461291188151983921858740041771 : Int) * 1 * 12624387619030046745121796729213820136613994731007193455237414535384539671712660461689988254328697229345865052990090570921186078501175465238086214321004861194240 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G035082P05LogY) * q11EdgeS004G035082P05LogP6) / ((1 : Rat) - (q11EdgeS004G035082P05LogY ^ 2)))) = N3.frac (3258472602146880334756962913026129938923210015721494793883750857389575850373672537351716392065231401516519535170402461291188151983921858740041771) (6312193809515023372560898364606910068306997365503596727618707267692269835856330230844994127164348614672932526495045285460593039250587732619043107160502430597120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G035082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G035082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G035082P05LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G035082P05LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((484389243043 : Int) * 1099511627776 - (968778486085 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G035082P05LogUp - q11EdgeS004G035082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (968778486085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (968778486085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (968778486085 : Int) = (1 : Int) * 1099511627776 * (968778486085 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G035082P05LogUp - q11EdgeS004G035082P05LogDown) / q11EdgeS004G035082P05LogDown) = N3.frac (1) (968778486085) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1140740200096899812176092242526980511467876445156853292358952049168267025924265370022486645174182954584607164612192096940532932731068627485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6312193809515023372560898364606910068306997365503596727618707267692269835856330230844994127164348614672932526495045285460593039250587732619043107160502430597120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (486038923332656799687189174074732075259638797143776948026640459612304777360937427775064547791654843329815804540118486980465664022295255411666319251358687155978240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-144401054782235045281218063099579266484150410235345523904188192864834787883305050744478973653852898715037368117352411970071441819924481864 : Int) * 6312193809515023372560898364606910068306997365503596727618707267692269835856330230844994127164348614672932526495045285460593039250587732619043107160502430597120 - (3258472602146880334756962913026129938923210015721494793883750857389575850373672537351716392065231401516519535170402461291188151983921858740041771 : Int) * 1140740200096899812176092242526980511467876445156853292358952049168267025924265370022486645174182954584607164612192096940532932731068627485) * (486038923332656799687189174074732075259638797143776948026640459612304777360937427775064547791654843329815804540118486980465664022295255411666319251358687155978240 : Int) = (-61525431635087460879876298423893614344082961181732134789991014601929090087162424005142065781690458132330087242991606336722318809810146765139381015734333250069743 : Int) * 1140740200096899812176092242526980511467876445156853292358952049168267025924265370022486645174182954584607164612192096940532932731068627485 * 6312193809515023372560898364606910068306997365503596727618707267692269835856330230844994127164348614672932526495045285460593039250587732619043107160502430597120 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082P05LogY) * q11EdgeS004G035082P05LogP6) / ((1 : Rat) - (q11EdgeS004G035082P05LogY ^ 2))))) = N3.frac (-61525431635087460879876298423893614344082961181732134789991014601929090087162424005142065781690458132330087242991606336722318809810146765139381015734333250069743) (486038923332656799687189174074732075259638797143776948026640459612304777360937427775064547791654843329815804540118486980465664022295255411666319251358687155978240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G035082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (486038923332656799687189174074732075259638797143776948026640459612304777360937427775064547791654843329815804540118486980465664022295255411666319251358687155978240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (46352283795610122650832097442124564672435645784738249590553327523451307045072310235506491450467571576100902990352486322447363283376241246382362294326657024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-61525431635087460879876298423893614344082961181732134789991014601929090087162424005142065781690458132330087242991606336722318809810146765139381015734333250069743 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 486038923332656799687189174074732075259638797143776948026640459612304777360937427775064547791654843329815804540118486980465664022295255411666319251358687155978240) * (46352283795610122650832097442124564672435645784738249590553327523451307045072310235506491450467571576100902990352486322447363283376241246382362294326657024000000000000000000000 : Int) = (26261432429822446541341191504864517571065136474580944839669348130326555190822819388720989658618443693677797593326863196800957763308524983076605687364691998039087111908754285633 : Int) * 486038923332656799687189174074732075259638797143776948026640459612304777360937427775064547791654843329815804540118486980465664022295255411666319251358687155978240 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082P05LogY) * q11EdgeS004G035082P05LogP6) / ((1 : Rat) - (q11EdgeS004G035082P05LogY ^ 2))))) + ((q11EdgeS004G035082P05LogK : Rat) * L2.lo)) = N3.frac (26261432429822446541341191504864517571065136474580944839669348130326555190822819388720989658618443693677797593326863196800957763308524983076605687364691998039087111908754285633) (46352283795610122650832097442124564672435645784738249590553327523451307045072310235506491450467571576100902990352486322447363283376241246382362294326657024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1140740200096899812176092242526980511467876445156853292358952049168267025924265370022486645174182954584607164612192096940532932731068627485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6312193809515023372560898364606910068306997365503596727618707267692269835856330230844994127164348614672932526495045285460593039250587732619043107160502430597120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (486038923332656799687189174074732075259638797143776948026640459612304777360937427775064547791654843329815804540118486980465664022295255411666319251358687155978240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-144401054782235045281218063099579266484150410235345523904188192864834787883305050744478973653852898715037368117352411970071441819924481864 : Int) * 6312193809515023372560898364606910068306997365503596727618707267692269835856330230844994127164348614672932526495045285460593039250587732619043107160502430597120 + (3258472602146880334756962913026129938923210015721494793883750857389575850373672537351716392065231401516519535170402461291188151983921858740041771 : Int) * 1140740200096899812176092242526980511467876445156853292358952049168267025924265370022486645174182954584607164612192096940532932731068627485) * (486038923332656799687189174074732075259638797143776948026640459612304777360937427775064547791654843329815804540118486980465664022295255411666319251358687155978240 : Int) = (-61525431635086959075095567804322061771794355157721540615648593491730831989530386010461108236119705968005709197355772792713902567831107922163975491768087283637009 : Int) * 1140740200096899812176092242526980511467876445156853292358952049168267025924265370022486645174182954584607164612192096940532932731068627485 * 6312193809515023372560898364606910068306997365503596727618707267692269835856330230844994127164348614672932526495045285460593039250587732619043107160502430597120 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082P05LogY) * q11EdgeS004G035082P05LogP6) / ((1 : Rat) - (q11EdgeS004G035082P05LogY ^ 2))))) = N3.frac (-61525431635086959075095567804322061771794355157721540615648593491730831989530386010461108236119705968005709197355772792713902567831107922163975491768087283637009) (486038923332656799687189174074732075259638797143776948026640459612304777360937427775064547791654843329815804540118486980465664022295255411666319251358687155978240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (486038923332656799687189174074732075259638797143776948026640459612304777360937427775064547791654843329815804540118486980465664022295255411666319251358687155978240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (968778486085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (97207784666531359937437834814946415051927759428755389605328091922460955472187485555012909558330968665963160908023697396093132804459051082333263850271737431195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-61525431635086959075095567804322061771794355157721540615648593491730831989530386010461108236119705968005709197355772792713902567831107922163975491768087283637009 : Int) * 968778486085 + (1 : Int) * 486038923332656799687189174074732075259638797143776948026640459612304777360937427775064547791654843329815804540118486980465664022295255411666319251358687155978240) * (97207784666531359937437834814946415051927759428755389605328091922460955472187485555012909558330968665963160908023697396093132804459051082333263850271737431195648 : Int) = (-12305086326917051245876868579631058446652345710443326213901841885936277102668754636924300414592708294004446860635462198104679448263606532085589308285297574885533 : Int) * 486038923332656799687189174074732075259638797143776948026640459612304777360937427775064547791654843329815804540118486980465664022295255411666319251358687155978240 * 968778486085 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082P05LogY) * q11EdgeS004G035082P05LogP6) / ((1 : Rat) - (q11EdgeS004G035082P05LogY ^ 2))))) + ((q11EdgeS004G035082P05LogUp - q11EdgeS004G035082P05LogDown) / q11EdgeS004G035082P05LogDown)) = N3.frac (-12305086326917051245876868579631058446652345710443326213901841885936277102668754636924300414592708294004446860635462198104679448263606532085589308285297574885533) (97207784666531359937437834814946415051927759428755389605328091922460955472187485555012909558330968665963160908023697396093132804459051082333263850271737431195648) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G035082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (97207784666531359937437834814946415051927759428755389605328091922460955472187485555012909558330968665963160908023697396093132804459051082333263850271737431195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (46352283795610122650832097442124564672435645784738249590553327523451307045072310235506491450467571576100902990352486322447363283376241246382362294326657024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-12305086326917051245876868579631058446652345710443326213901841885936277102668754636924300414592708294004446860635462198104679448263606532085589308285297574885533 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 97207784666531359937437834814946415051927759428755389605328091922460955472187485555012909558330968665963160908023697396093132804459051082333263850271737431195648) * (46352283795610122650832097442124564672435645784738249590553327523451307045072310235506491450467571576100902990352486322447363283376241246382362294326657024000000000000000000000 : Int) = (26261432429870340509062939327537454860351599430398189922118445188564725959736593047486102391132620452451879537564186022187838387415145065139508151118405666009147872335405161407 : Int) * 97207784666531359937437834814946415051927759428755389605328091922460955472187485555012909558330968665963160908023697396093132804459051082333263850271737431195648 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082P05LogY) * q11EdgeS004G035082P05LogP6) / ((1 : Rat) - (q11EdgeS004G035082P05LogY ^ 2))))) + ((q11EdgeS004G035082P05LogUp - q11EdgeS004G035082P05LogDown) / q11EdgeS004G035082P05LogDown)) + ((q11EdgeS004G035082P05LogK : Rat) * L2.hi)) = N3.frac (26261432429870340509062939327537454860351599430398189922118445188564725959736593047486102391132620452451879537564186022187838387415145065139508151118405666009147872335405161407) (46352283795610122650832097442124564672435645784738249590553327523451307045072310235506491450467571576100902990352486322447363283376241246382362294326657024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (46352283795610122650832097442124564672435645784738249590553327523451307045072310235506491450467571576100902990352486322447363283376241246382362294326657024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (622941265331 : Int) * 46352283795610122650832097442124564672435645784738249590553327523451307045072310235506491450467571576100902990352486322447363283376241246382362294326657024000000000000000000000 ≤ (26261432429822446541341191504864517571065136474580944839669348130326555190822819388720989658618443693677797593326863196800957763308524983076605687364691998039087111908754285633 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24535896071344069087163878942179240477123059563529788496947101477160856400472246426625023732370683767615113335456753820153991675980277950539885339019635543857098980755880542208 rfl
  have hInt115 : (26261432429822446541341191504864517571065136474580944839669348130326555190822819388720989658618443693677797593326863196800957763308524983076605687364691998039087111908754285633 : Int) * 1099511627776 < ((622941265331 : Int)+1) * 46352283795610122650832097442124564672435645784738249590553327523451307045072310235506491450467571576100902990352486322447363283376241246382362294326657024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21816387724266053563668218499945324195312586221208461093606226046290450644600063808881467718096887808485789654895732502293371607395963295842476955307021480142901019244119457791 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082P05LogY) * q11EdgeS004G035082P05LogP6) / ((1 : Rat) - (q11EdgeS004G035082P05LogY ^ 2))))) + ((q11EdgeS004G035082P05LogK : Rat) * L2.lo))) = N3.frac (622941265331) 1099511627776 := root129_rdn_cert (622941265331 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (46352283795610122650832097442124564672435645784738249590553327523451307045072310235506491450467571576100902990352486322447363283376241246382362294326657024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((622941265333 : Int)-1) * 46352283795610122650832097442124564672435645784738249590553327523451307045072310235506491450467571576100902990352486322447363283376241246382362294326657024000000000000000000000 < (26261432429870340509062939327537454860351599430398189922118445188564725959736593047486102391132620452451879537564186022187838387415145065139508151118405666009147872335405161407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30843586686124097179236859706582565916830922754329574071257986778754364291060206757924301318181640939903892938632799464171260599196624649124077279474078850188367655082584440831 rfl
  have hInt119 : (26261432429870340509062939327537454860351599430398189922118445188564725959736593047486102391132620452451879537564186022187838387415145065139508151118405666009147872335405161407 : Int) * 1099511627776 ≤ (622941265333 : Int) * 46352283795610122650832097442124564672435645784738249590553327523451307045072310235506491450467571576100902990352486322447363283376241246382362294326657024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15508697109486025471595237735541998755604723030408675519295340744696942754012103477582190132285930636197010051719686858276102684179616597258285014852578173811632344917415559168 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082P05LogY) * q11EdgeS004G035082P05LogP6) / ((1 : Rat) - (q11EdgeS004G035082P05LogY ^ 2))))) + ((q11EdgeS004G035082P05LogUp - q11EdgeS004G035082P05LogDown) / q11EdgeS004G035082P05LogDown)) + ((q11EdgeS004G035082P05LogK : Rat) * L2.hi))) = N3.frac (622941265333) 1099511627776 := root129_rup_cert (622941265333 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G035082P05LogPositive.lo = N3.frac (622941265331) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G035082P05LogPositive.hi = N3.frac (622941265333) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (622941265331 : Int) * 1099511627776 = (622941265331 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082P05LogY) * q11EdgeS004G035082P05LogP6) / ((1 : Rat) - (q11EdgeS004G035082P05LogY ^ 2))))) + ((q11EdgeS004G035082P05LogK : Rat) * L2.lo))) = q11EdgeS004G035082P05LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (622941265333 : Int) * 1099511627776 = (622941265333 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G035082P05LogY * q11EdgeS004G035082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082P05LogY) * q11EdgeS004G035082P05LogP6) / ((1 : Rat) - (q11EdgeS004G035082P05LogY ^ 2))))) + ((q11EdgeS004G035082P05LogUp - q11EdgeS004G035082P05LogDown) / q11EdgeS004G035082P05LogDown)) + ((q11EdgeS004G035082P05LogK : Rat) * L2.hi))) = q11EdgeS004G035082P05LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G035082P05LogValue : QI := ⟨((622941265331 : Rat) / 1099511627776), ((622941265333 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G035082P05LogValue_exact : logI q11EdgeS004G035082P05LogArgument = q11EdgeS004G035082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G035082P05LogArgument q11EdgeS004G035082P05LogK q11EdgeS004G035082P05LogPositive q11EdgeS004G035082P05LogValue q11EdgeS004G035082P05LogK_exact q11EdgeS004G035082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P05LogArgument = N3.frac (489587822588037429348377927738677529) (277827961440464629203992026506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (277827961440464629203992026506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 277827961440464629203992026506249999 rfl
  have hInt7 : (0 : Int) * 277827961440464629203992026506250000 < (489587822588037429348377927738677529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 489587822588037429348377927738677528 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G035082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082P05LogPositive.lo = N3.frac (622941265331) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G035082P05LogPositive.hi = N3.frac (622941265333) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G035082P05LogValue.lo = N3.frac (622941265331) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G035082P05LogValue.hi = N3.frac (622941265333) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (622941265331 : Int) * 1099511627776 = (622941265331 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G035082P05LogPositive.lo = q11EdgeS004G035082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (622941265333 : Int) * 1099511627776 = (622941265333 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G035082P05LogPositive.hi = q11EdgeS004G035082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G035082P05AtanMagnitude : Rat := ((458295226202425477 : Rat) / 528728009687500000)
def q11EdgeS004G035082P05AtanReduced : Rat := ((458295226202425477 : Rat) / 528728009687500000)
def q11EdgeS004G035082P05AtanRatio : Rat := ((246996875747201908 : Rat) / 3489797717357276431)
def q11EdgeS004G035082P05AtanDown : Rat := ((19454991299 : Rat) / 274877906944)
def q11EdgeS004G035082P05AtanUp : Rat := ((77819965197 : Rat) / 1099511627776)
def q11EdgeS004G035082P05AtanIndex : Nat := 3
theorem q11EdgeS004G035082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G035082P05AtanArgument = q11EdgeS004G035082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G035082P05AtanArgument = N3.frac (458295226202425477) (528728009687500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (528728009687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 528728009687499999 rfl
  have hInt5 : (0 : Int) * 528728009687500000 ≤ (458295226202425477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 458295226202425477 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G035082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G035082P05AtanMagnitude = N3.frac (458295226202425477) (528728009687500000) := rfl
  have hInt8 : (528728009687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (528728009687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (458295226202425477 : Int) * 528728009687500000 = (458295226202425477 : Int) * 528728009687500000 := rfl
  have hBridge11 : q11EdgeS004G035082P05AtanArgument = q11EdgeS004G035082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G035082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G035082P05AtanMagnitude = q11EdgeS004G035082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G035082P05AtanMagnitude = N3.frac (458295226202425477) (528728009687500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (528728009687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 528728009687499999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (458295226202425477 : Int) * 1 ≤ (1 : Int) * 528728009687500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70432783485074523 rfl
  have hBridge6 : q11EdgeS004G035082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G035082P05AtanReduced = N3.frac (458295226202425477) (528728009687500000) := rfl
  have hInt8 : (528728009687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (528728009687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (458295226202425477 : Int) * 528728009687500000 = (458295226202425477 : Int) * 528728009687500000 := rfl
  have hBridge11 : q11EdgeS004G035082P05AtanMagnitude = q11EdgeS004G035082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G035082P05AtanIndex_exact : atIdx q11EdgeS004G035082P05AtanReduced = q11EdgeS004G035082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G035082P05AtanReduced = N3.frac (458295226202425477) (528728009687500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (528728009687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 528728009687499999 rfl
  have hInt12 : (1 : Int) * 528728009687500000 ≤ (458295226202425477 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3137633799931903816 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (528728009687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 528728009687499999 rfl
  have hInt24 : (3 : Int) * 528728009687500000 ≤ (458295226202425477 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2080177780556903816 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (528728009687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 528728009687499999 rfl
  have hInt36 : (5 : Int) * 528728009687500000 ≤ (458295226202425477 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1022721761181903816 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082P05AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G035082P05AtanIndex]
theorem q11EdgeS004G035082P05AtanRatio_exact : (q11EdgeS004G035082P05AtanReduced - (q11EdgeS004G035082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G035082P05AtanReduced * ((q11EdgeS004G035082P05AtanIndex : Rat) / 4)) = q11EdgeS004G035082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G035082P05AtanReduced = N3.frac (458295226202425477) (528728009687500000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G035082P05AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G035082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G035082P05AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G035082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (528728009687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (528728009687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((458295226202425477 : Int) * 4 - (3 : Int) * 528728009687500000) * (528728009687500000 : Int) = (61749218936800477 : Int) * 528728009687500000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G035082P05AtanReduced - ((q11EdgeS004G035082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (61749218936800477) (528728009687500000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (528728009687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2114912038750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (458295226202425477 : Int) * (3 : Int) * (2114912038750000000 : Int) = (1374885678607276431 : Int) * 528728009687500000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G035082P05AtanReduced * ((q11EdgeS004G035082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (1374885678607276431) (2114912038750000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2114912038750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2114912038750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2114912038750000000 + (1374885678607276431 : Int) * 1) * (2114912038750000000 : Int) = (3489797717357276431 : Int) * 1 * 2114912038750000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G035082P05AtanReduced * ((q11EdgeS004G035082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3489797717357276431) (2114912038750000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (528728009687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2114912038750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3489797717357276431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3489797717357276431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (61749218936800477 : Int) * 2114912038750000000 * (3489797717357276431 : Int) = (246996875747201908 : Int) * 528728009687500000 * (3489797717357276431 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G035082P05AtanReduced - ((q11EdgeS004G035082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G035082P05AtanReduced * ((q11EdgeS004G035082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (246996875747201908) (3489797717357276431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G035082P05AtanRatio = N3.frac (246996875747201908) (3489797717357276431) := rfl
  have hInt35 : (3489797717357276431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3489797717357276431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (246996875747201908 : Int) * 3489797717357276431 = (246996875747201908 : Int) * 3489797717357276431 := rfl
  have hBridge38 : ((q11EdgeS004G035082P05AtanReduced - ((q11EdgeS004G035082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G035082P05AtanReduced * ((q11EdgeS004G035082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G035082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G035082P05AtanDown_exact : rdn q11EdgeS004G035082P05AtanRatio = q11EdgeS004G035082P05AtanDown := by
  have hBridge1 : q11EdgeS004G035082P05AtanRatio = N3.frac (246996875747201908) (3489797717357276431) := rfl
  have hInt2 : 0 < (3489797717357276431 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (77819965196 : Int) * 3489797717357276431 ≤ (246996875747201908 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2568889184641901132 rfl
  have hInt4 : (246996875747201908 : Int) * 1099511627776 < ((77819965196 : Int)+1) * 3489797717357276431 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 920908532715375298 rfl
  have hBridge5 : (rdn q11EdgeS004G035082P05AtanRatio) = N3.frac (77819965196) 1099511627776 := root129_rdn_cert (77819965196 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G035082P05AtanDown = N3.frac (19454991299) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77819965196 : Int) * 274877906944 = (19454991299 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G035082P05AtanRatio) = q11EdgeS004G035082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G035082P05AtanUp_exact : rup q11EdgeS004G035082P05AtanRatio = q11EdgeS004G035082P05AtanUp := by
  have hBridge1 : q11EdgeS004G035082P05AtanRatio = N3.frac (246996875747201908) (3489797717357276431) := rfl
  have hInt2 : 0 < (3489797717357276431 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((77819965197 : Int)-1) * 3489797717357276431 < (246996875747201908 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2568889184641901131 rfl
  have hInt4 : (246996875747201908 : Int) * 1099511627776 ≤ (77819965197 : Int) * 3489797717357276431 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 920908532715375299 rfl
  have hBridge5 : (rup q11EdgeS004G035082P05AtanRatio) = N3.frac (77819965197) 1099511627776 := root129_rup_cert (77819965197 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G035082P05AtanUp = N3.frac (77819965197) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77819965197 : Int) * 1099511627776 = (77819965197 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G035082P05AtanRatio) = q11EdgeS004G035082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G035082P05AtanH0 : Rat := ((8518791349107882525655190925064833241498156858386599750813427137709536090175874432996262846372141210954101385281073293 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G035082P05AtanH1 : Rat := ((37531683387385304748164539594668092494249606885757166304612400976833553662865891677687413118747 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G035082P05AtanH2 : Rat := ((297866426084629111451321291507217399422865434223598492529783649395345533 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G035082P05AtanH3 : Rat := ((562997034794044516853054196520312502075139309295 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G035082P05AtanH4 : Rat := ((827730030807060066243887 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G035082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G035082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G035082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G035082P05AtanP1 : Rat := ((378496686444165707401 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G035082P05AtanP2 : Rat := ((143259741649213092769531521803030746174801 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G035082P05AtanP3 : Rat := ((54223337515074394612785478519953888824280561569969360965402201 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G035082P05AtanP4 : Rat := ((20523353577399280469421756833056417338678238411989844061561470106699670893647389601 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G035082P05AtanP5 : Rat := ((7768021323767642016407054713138827186897361927432760205543796388305021193123969688460144925185216137001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G035082P05AtanP6 : Rat := ((2940170331273674223621735006714896253195572418263629824509902525389582163455797135850822331026504101138472225124129695644401 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G035082P05AtanH6_exact : hsum (-q11EdgeS004G035082P05AtanDown ^ 2) 6 0 = q11EdgeS004G035082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G035082P05AtanDown = N3.frac (19454991299) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19454991299 : Int) * (19454991299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (378496686444165707401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanDown) = N3.frac (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P05AtanDown ^ 2) = (q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanDown) := pow_two q11EdgeS004G035082P05AtanDown
  have hBridge8 : (q11EdgeS004G035082P05AtanDown ^ 2) = N3.frac (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P05AtanDown ^ 2)) = N3.frac (-378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G035082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G035082P05AtanH5_exact : hsum (-q11EdgeS004G035082P05AtanDown ^ 2) 5 1 = q11EdgeS004G035082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G035082P05AtanDown = N3.frac (19454991299) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19454991299 : Int) * (19454991299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (378496686444165707401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanDown) = N3.frac (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P05AtanDown ^ 2) = (q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanDown) := pow_two q11EdgeS004G035082P05AtanDown
  have hBridge8 : (q11EdgeS004G035082P05AtanDown ^ 2) = N3.frac (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P05AtanDown ^ 2)) = N3.frac (-378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-378496686444165707401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P05AtanDown ^ 2)) * q11EdgeS004G035082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G035082P05AtanDown ^ 2)) * q11EdgeS004G035082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G035082P05AtanDown ^ 2)) * q11EdgeS004G035082P05AtanH6)) = q11EdgeS004G035082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P05AtanDown ^ 2) 5 0 q11EdgeS004G035082P05AtanH6 q11EdgeS004G035082P05AtanH5 q11EdgeS004G035082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_904260d2fba217ca : q11EdgeS004G035082P05AtanH4 = N3.frac (827730030807060066243887) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G035082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P05AtanH4_exact : hsum (-q11EdgeS004G035082P05AtanDown ^ 2) 4 2 = q11EdgeS004G035082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G035082P05AtanDown = N3.frac (19454991299) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19454991299 : Int) * (19454991299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (378496686444165707401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanDown) = N3.frac (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P05AtanDown ^ 2) = (q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanDown) := pow_two q11EdgeS004G035082P05AtanDown
  have hBridge8 : (q11EdgeS004G035082P05AtanDown ^ 2) = N3.frac (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P05AtanDown ^ 2)) = N3.frac (-378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P05AtanH4 = N3.frac (827730030807060066243887) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_904260d2fba217ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-378496686444165707401 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-378496686444165707401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P05AtanDown ^ 2)) * q11EdgeS004G035082P05AtanH5) = N3.frac (-378496686444165707401) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-378496686444165707401 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827730030807060066243887 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G035082P05AtanDown ^ 2)) * q11EdgeS004G035082P05AtanH5)) = N3.frac (827730030807060066243887) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827730030807060066243887 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827730030807060066243887 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G035082P05AtanDown ^ 2)) * q11EdgeS004G035082P05AtanH5)) = q11EdgeS004G035082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P05AtanDown ^ 2) 4 1 q11EdgeS004G035082P05AtanH5 q11EdgeS004G035082P05AtanH4 q11EdgeS004G035082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_11b5cf95aab002bc : q11EdgeS004G035082P05AtanH3 = N3.frac (562997034794044516853054196520312502075139309295) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G035082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P05AtanH3_exact : hsum (-q11EdgeS004G035082P05AtanDown ^ 2) 3 3 = q11EdgeS004G035082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G035082P05AtanDown = N3.frac (19454991299) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19454991299 : Int) * (19454991299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (378496686444165707401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanDown) = N3.frac (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P05AtanDown ^ 2) = (q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanDown) := pow_two q11EdgeS004G035082P05AtanDown
  have hBridge8 : (q11EdgeS004G035082P05AtanDown ^ 2) = N3.frac (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P05AtanDown ^ 2)) = N3.frac (-378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P05AtanH3 = N3.frac (562997034794044516853054196520312502075139309295) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_11b5cf95aab002bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P05AtanH4 = N3.frac (827730030807060066243887) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_904260d2fba217ca
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-378496686444165707401 : Int) * (827730030807060066243887 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-313293073930799435146721054526795990346907687 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P05AtanDown ^ 2)) * q11EdgeS004G035082P05AtanH4) = N3.frac (-313293073930799435146721054526795990346907687) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-313293073930799435146721054526795990346907687 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562997034794044516853054196520312502075139309295 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G035082P05AtanDown ^ 2)) * q11EdgeS004G035082P05AtanH4)) = N3.frac (562997034794044516853054196520312502075139309295) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562997034794044516853054196520312502075139309295 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562997034794044516853054196520312502075139309295 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G035082P05AtanDown ^ 2)) * q11EdgeS004G035082P05AtanH4)) = q11EdgeS004G035082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P05AtanDown ^ 2) 3 2 q11EdgeS004G035082P05AtanH4 q11EdgeS004G035082P05AtanH3 q11EdgeS004G035082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1a892cc7344c4206 : q11EdgeS004G035082P05AtanH2 = N3.frac (297866426084629111451321291507217399422865434223598492529783649395345533) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G035082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P05AtanH2_exact : hsum (-q11EdgeS004G035082P05AtanDown ^ 2) 2 4 = q11EdgeS004G035082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G035082P05AtanDown = N3.frac (19454991299) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19454991299 : Int) * (19454991299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (378496686444165707401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanDown) = N3.frac (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P05AtanDown ^ 2) = (q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanDown) := pow_two q11EdgeS004G035082P05AtanDown
  have hBridge8 : (q11EdgeS004G035082P05AtanDown ^ 2) = N3.frac (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P05AtanDown ^ 2)) = N3.frac (-378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P05AtanH2 = N3.frac (297866426084629111451321291507217399422865434223598492529783649395345533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1a892cc7344c4206
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P05AtanH3 = N3.frac (562997034794044516853054196520312502075139309295) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_11b5cf95aab002bc
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-378496686444165707401 : Int) * (562997034794044516853054196520312502075139309295 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-213092512147436518389314355531253097284644626706275028138636209592295 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P05AtanDown ^ 2)) * q11EdgeS004G035082P05AtanH3) = N3.frac (-213092512147436518389314355531253097284644626706275028138636209592295) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-213092512147436518389314355531253097284644626706275028138636209592295 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297866426084629111451321291507217399422865434223598492529783649395345533 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G035082P05AtanDown ^ 2)) * q11EdgeS004G035082P05AtanH3)) = N3.frac (297866426084629111451321291507217399422865434223598492529783649395345533) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297866426084629111451321291507217399422865434223598492529783649395345533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297866426084629111451321291507217399422865434223598492529783649395345533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G035082P05AtanDown ^ 2)) * q11EdgeS004G035082P05AtanH3)) = q11EdgeS004G035082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P05AtanDown ^ 2) 2 3 q11EdgeS004G035082P05AtanH3 q11EdgeS004G035082P05AtanH2 q11EdgeS004G035082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1e8b8c81ebbb6bc5 : q11EdgeS004G035082P05AtanH1 = N3.frac (37531683387385304748164539594668092494249606885757166304612400976833553662865891677687413118747) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G035082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P05AtanH1_exact : hsum (-q11EdgeS004G035082P05AtanDown ^ 2) 1 5 = q11EdgeS004G035082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G035082P05AtanDown = N3.frac (19454991299) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19454991299 : Int) * (19454991299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (378496686444165707401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanDown) = N3.frac (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P05AtanDown ^ 2) = (q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanDown) := pow_two q11EdgeS004G035082P05AtanDown
  have hBridge8 : (q11EdgeS004G035082P05AtanDown ^ 2) = N3.frac (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P05AtanDown ^ 2)) = N3.frac (-378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P05AtanH1 = N3.frac (37531683387385304748164539594668092494249606885757166304612400976833553662865891677687413118747) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1e8b8c81ebbb6bc5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P05AtanH2 = N3.frac (297866426084629111451321291507217399422865434223598492529783649395345533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1a892cc7344c4206
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-378496686444165707401 : Int) * (297866426084629111451321291507217399422865434223598492529783649395345533 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-112741455275998126076336727137215921981529029189335607143474527235412756760570652581770389733 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P05AtanDown ^ 2)) * q11EdgeS004G035082P05AtanH2) = N3.frac (-112741455275998126076336727137215921981529029189335607143474527235412756760570652581770389733) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-112741455275998126076336727137215921981529029189335607143474527235412756760570652581770389733 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37531683387385304748164539594668092494249606885757166304612400976833553662865891677687413118747 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G035082P05AtanDown ^ 2)) * q11EdgeS004G035082P05AtanH2)) = N3.frac (37531683387385304748164539594668092494249606885757166304612400976833553662865891677687413118747) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37531683387385304748164539594668092494249606885757166304612400976833553662865891677687413118747 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37531683387385304748164539594668092494249606885757166304612400976833553662865891677687413118747 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G035082P05AtanDown ^ 2)) * q11EdgeS004G035082P05AtanH2)) = q11EdgeS004G035082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P05AtanDown ^ 2) 1 4 q11EdgeS004G035082P05AtanH2 q11EdgeS004G035082P05AtanH1 q11EdgeS004G035082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_15128fa45367233f : q11EdgeS004G035082P05AtanH0 = N3.frac (8518791349107882525655190925064833241498156858386599750813427137709536090175874432996262846372141210954101385281073293) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G035082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P05AtanH0_exact : hsum (-q11EdgeS004G035082P05AtanDown ^ 2) 0 6 = q11EdgeS004G035082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G035082P05AtanDown = N3.frac (19454991299) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19454991299 : Int) * (19454991299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (378496686444165707401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanDown) = N3.frac (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P05AtanDown ^ 2) = (q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanDown) := pow_two q11EdgeS004G035082P05AtanDown
  have hBridge8 : (q11EdgeS004G035082P05AtanDown ^ 2) = N3.frac (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P05AtanDown ^ 2)) = N3.frac (-378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P05AtanH0 = N3.frac (8518791349107882525655190925064833241498156858386599750813427137709536090175874432996262846372141210954101385281073293) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_15128fa45367233f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P05AtanH1 = N3.frac (37531683387385304748164539594668092494249606885757166304612400976833553662865891677687413118747) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1e8b8c81ebbb6bc5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-378496686444165707401 : Int) * (37531683387385304748164539594668092494249606885757166304612400976833553662865891677687413118747 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-14205617798796878753988696622518123164424177373573543214125152647428030963990240038139189451373332508083988869746547 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P05AtanDown ^ 2)) * q11EdgeS004G035082P05AtanH1) = N3.frac (-14205617798796878753988696622518123164424177373573543214125152647428030963990240038139189451373332508083988869746547) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-14205617798796878753988696622518123164424177373573543214125152647428030963990240038139189451373332508083988869746547 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8518791349107882525655190925064833241498156858386599750813427137709536090175874432996262846372141210954101385281073293 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G035082P05AtanDown ^ 2)) * q11EdgeS004G035082P05AtanH1)) = N3.frac (8518791349107882525655190925064833241498156858386599750813427137709536090175874432996262846372141210954101385281073293) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8518791349107882525655190925064833241498156858386599750813427137709536090175874432996262846372141210954101385281073293 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8518791349107882525655190925064833241498156858386599750813427137709536090175874432996262846372141210954101385281073293 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G035082P05AtanDown ^ 2)) * q11EdgeS004G035082P05AtanH1)) = q11EdgeS004G035082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P05AtanDown ^ 2) 0 5 q11EdgeS004G035082P05AtanH1 q11EdgeS004G035082P05AtanH0 q11EdgeS004G035082P05AtanH1_exact hBridge33
theorem q11EdgeS004G035082P05AtanP0_exact : (q11EdgeS004G035082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G035082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G035082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G035082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b8a173d158cca908 : q11EdgeS004G035082P05AtanP1 = N3.frac (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G035082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P05AtanP1_exact : (q11EdgeS004G035082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G035082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G035082P05AtanP1 = N3.frac (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b8a173d158cca908
  have hBridge2 : q11EdgeS004G035082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G035082P05AtanDown = N3.frac (19454991299) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19454991299 : Int) * (19454991299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (378496686444165707401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanDown) = N3.frac (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P05AtanDown ^ 2) = (q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanDown) := pow_two q11EdgeS004G035082P05AtanDown
  have hBridge10 : (q11EdgeS004G035082P05AtanDown ^ 2) = N3.frac (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (378496686444165707401 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (378496686444165707401 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P05AtanP0 * (q11EdgeS004G035082P05AtanDown ^ 2)) = N3.frac (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (378496686444165707401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (378496686444165707401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P05AtanP0 * (q11EdgeS004G035082P05AtanDown ^ 2)) = q11EdgeS004G035082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P05AtanDown ^ 2) 0 q11EdgeS004G035082P05AtanP0 q11EdgeS004G035082P05AtanP1 q11EdgeS004G035082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b28afc4dcc87dc98 : q11EdgeS004G035082P05AtanP2 = N3.frac (143259741649213092769531521803030746174801) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G035082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P05AtanP2_exact : (q11EdgeS004G035082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G035082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G035082P05AtanP2 = N3.frac (143259741649213092769531521803030746174801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b28afc4dcc87dc98
  have hBridge2 : q11EdgeS004G035082P05AtanP1 = N3.frac (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b8a173d158cca908
  have hBridge3 : q11EdgeS004G035082P05AtanDown = N3.frac (19454991299) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19454991299 : Int) * (19454991299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (378496686444165707401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanDown) = N3.frac (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P05AtanDown ^ 2) = (q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanDown) := pow_two q11EdgeS004G035082P05AtanDown
  have hBridge10 : (q11EdgeS004G035082P05AtanDown ^ 2) = N3.frac (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (378496686444165707401 : Int) * (378496686444165707401 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (143259741649213092769531521803030746174801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P05AtanP1 * (q11EdgeS004G035082P05AtanDown ^ 2)) = N3.frac (143259741649213092769531521803030746174801) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (143259741649213092769531521803030746174801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (143259741649213092769531521803030746174801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P05AtanP1 * (q11EdgeS004G035082P05AtanDown ^ 2)) = q11EdgeS004G035082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P05AtanDown ^ 2) 1 q11EdgeS004G035082P05AtanP1 q11EdgeS004G035082P05AtanP2 q11EdgeS004G035082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fa3adcc6382368f9 : q11EdgeS004G035082P05AtanP3 = N3.frac (54223337515074394612785478519953888824280561569969360965402201) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G035082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P05AtanP3_exact : (q11EdgeS004G035082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G035082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G035082P05AtanP3 = N3.frac (54223337515074394612785478519953888824280561569969360965402201) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fa3adcc6382368f9
  have hBridge2 : q11EdgeS004G035082P05AtanP2 = N3.frac (143259741649213092769531521803030746174801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b28afc4dcc87dc98
  have hBridge3 : q11EdgeS004G035082P05AtanDown = N3.frac (19454991299) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19454991299 : Int) * (19454991299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (378496686444165707401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanDown) = N3.frac (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P05AtanDown ^ 2) = (q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanDown) := pow_two q11EdgeS004G035082P05AtanDown
  have hBridge10 : (q11EdgeS004G035082P05AtanDown ^ 2) = N3.frac (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (143259741649213092769531521803030746174801 : Int) * (378496686444165707401 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (54223337515074394612785478519953888824280561569969360965402201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P05AtanP2 * (q11EdgeS004G035082P05AtanDown ^ 2)) = N3.frac (54223337515074394612785478519953888824280561569969360965402201) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54223337515074394612785478519953888824280561569969360965402201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (54223337515074394612785478519953888824280561569969360965402201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P05AtanP2 * (q11EdgeS004G035082P05AtanDown ^ 2)) = q11EdgeS004G035082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P05AtanDown ^ 2) 2 q11EdgeS004G035082P05AtanP2 q11EdgeS004G035082P05AtanP3 q11EdgeS004G035082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e2d86b1bf45f6db1 : q11EdgeS004G035082P05AtanP4 = N3.frac (20523353577399280469421756833056417338678238411989844061561470106699670893647389601) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G035082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P05AtanP4_exact : (q11EdgeS004G035082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G035082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G035082P05AtanP4 = N3.frac (20523353577399280469421756833056417338678238411989844061561470106699670893647389601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e2d86b1bf45f6db1
  have hBridge2 : q11EdgeS004G035082P05AtanP3 = N3.frac (54223337515074394612785478519953888824280561569969360965402201) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fa3adcc6382368f9
  have hBridge3 : q11EdgeS004G035082P05AtanDown = N3.frac (19454991299) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19454991299 : Int) * (19454991299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (378496686444165707401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanDown) = N3.frac (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P05AtanDown ^ 2) = (q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanDown) := pow_two q11EdgeS004G035082P05AtanDown
  have hBridge10 : (q11EdgeS004G035082P05AtanDown ^ 2) = N3.frac (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54223337515074394612785478519953888824280561569969360965402201 : Int) * (378496686444165707401 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (20523353577399280469421756833056417338678238411989844061561470106699670893647389601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P05AtanP3 * (q11EdgeS004G035082P05AtanDown ^ 2)) = N3.frac (20523353577399280469421756833056417338678238411989844061561470106699670893647389601) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20523353577399280469421756833056417338678238411989844061561470106699670893647389601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (20523353577399280469421756833056417338678238411989844061561470106699670893647389601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P05AtanP3 * (q11EdgeS004G035082P05AtanDown ^ 2)) = q11EdgeS004G035082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P05AtanDown ^ 2) 3 q11EdgeS004G035082P05AtanP3 q11EdgeS004G035082P05AtanP4 q11EdgeS004G035082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fd666eb32d1dae4d : q11EdgeS004G035082P05AtanP5 = N3.frac (7768021323767642016407054713138827186897361927432760205543796388305021193123969688460144925185216137001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G035082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P05AtanP5_exact : (q11EdgeS004G035082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G035082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G035082P05AtanP5 = N3.frac (7768021323767642016407054713138827186897361927432760205543796388305021193123969688460144925185216137001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_fd666eb32d1dae4d
  have hBridge2 : q11EdgeS004G035082P05AtanP4 = N3.frac (20523353577399280469421756833056417338678238411989844061561470106699670893647389601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e2d86b1bf45f6db1
  have hBridge3 : q11EdgeS004G035082P05AtanDown = N3.frac (19454991299) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19454991299 : Int) * (19454991299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (378496686444165707401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanDown) = N3.frac (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P05AtanDown ^ 2) = (q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanDown) := pow_two q11EdgeS004G035082P05AtanDown
  have hBridge10 : (q11EdgeS004G035082P05AtanDown ^ 2) = N3.frac (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20523353577399280469421756833056417338678238411989844061561470106699670893647389601 : Int) * (378496686444165707401 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (7768021323767642016407054713138827186897361927432760205543796388305021193123969688460144925185216137001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P05AtanP4 * (q11EdgeS004G035082P05AtanDown ^ 2)) = N3.frac (7768021323767642016407054713138827186897361927432760205543796388305021193123969688460144925185216137001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7768021323767642016407054713138827186897361927432760205543796388305021193123969688460144925185216137001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (7768021323767642016407054713138827186897361927432760205543796388305021193123969688460144925185216137001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P05AtanP4 * (q11EdgeS004G035082P05AtanDown ^ 2)) = q11EdgeS004G035082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P05AtanDown ^ 2) 4 q11EdgeS004G035082P05AtanP4 q11EdgeS004G035082P05AtanP5 q11EdgeS004G035082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b2689a4971455c79 : q11EdgeS004G035082P05AtanP6 = N3.frac (2940170331273674223621735006714896253195572418263629824509902525389582163455797135850822331026504101138472225124129695644401) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G035082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P05AtanP6_exact : (q11EdgeS004G035082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G035082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G035082P05AtanP6 = N3.frac (2940170331273674223621735006714896253195572418263629824509902525389582163455797135850822331026504101138472225124129695644401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b2689a4971455c79
  have hBridge2 : q11EdgeS004G035082P05AtanP5 = N3.frac (7768021323767642016407054713138827186897361927432760205543796388305021193123969688460144925185216137001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_fd666eb32d1dae4d
  have hBridge3 : q11EdgeS004G035082P05AtanDown = N3.frac (19454991299) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19454991299 : Int) * (19454991299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (378496686444165707401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanDown) = N3.frac (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P05AtanDown ^ 2) = (q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanDown) := pow_two q11EdgeS004G035082P05AtanDown
  have hBridge10 : (q11EdgeS004G035082P05AtanDown ^ 2) = N3.frac (378496686444165707401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7768021323767642016407054713138827186897361927432760205543796388305021193123969688460144925185216137001 : Int) * (378496686444165707401 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (2940170331273674223621735006714896253195572418263629824509902525389582163455797135850822331026504101138472225124129695644401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P05AtanP5 * (q11EdgeS004G035082P05AtanDown ^ 2)) = N3.frac (2940170331273674223621735006714896253195572418263629824509902525389582163455797135850822331026504101138472225124129695644401) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2940170331273674223621735006714896253195572418263629824509902525389582163455797135850822331026504101138472225124129695644401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (2940170331273674223621735006714896253195572418263629824509902525389582163455797135850822331026504101138472225124129695644401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P05AtanP5 * (q11EdgeS004G035082P05AtanDown ^ 2)) = q11EdgeS004G035082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P05AtanDown ^ 2) 5 q11EdgeS004G035082P05AtanP5 q11EdgeS004G035082P05AtanP6 q11EdgeS004G035082P05AtanP5_exact hBridge19
def q11EdgeS004G035082P05AtanSeries : QI := ⟨((162791619944992079696381898035285426237365166196674316284505754129141849887269815417268815308274867659078200744999516181046465239035706091719515060333141 : Rat) / (45045 * 2 ^ 494)), ((162791619947087864920727529903359946524192659558223076570811044136883135652244152399846864590907787487364921413541057674311156103845830629786411433432491 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G035082P05AtanShifted : QI := ⟨((156913436807091276090499009696066733656057419253380796443970455594786909885729268298212197165247836369980073564505010174405045752458599516598691835740841388481100736581 : Rat) / (4295825958251953125 * 2 ^ 494)), ((156913436807291145744834941115632189284827567567965170666331211398162529747809831048553024721124144206654327242969123362683425648792970358928688003161389302285880956859 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G035082P05AtanPositive : QI := ⟨((156913436807091276090499009696066733656057419253380796443970455594786909885729268298212197165247836369980073564505010174405045752458599516598691835740841388481100736581 : Rat) / (4295825958251953125 * 2 ^ 494)), ((156913436807291145744834941115632189284827567567965170666331211398162529747809831048553024721124144206654327242969123362683425648792970358928688003161389302285880956859 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G035082P05AtanValue : QI := ⟨((98153420397 : Rat) / 137438953472), ((392613681589 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_0362fa1fe21b9c80 : q11EdgeS004G035082P05AtanSeries.lo = N3.frac (162791619944992079696381898035285426237365166196674316284505754129141849887269815417268815308274867659078200744999516181046465239035706091719515060333141) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G035082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4aacff9061825ded : q11EdgeS004G035082P05AtanSeries.hi = N3.frac (162791619947087864920727529903359946524192659558223076570811044136883135652244152399846864590907787487364921413541057674311156103845830629786411433432491) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G035082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P05AtanSeries_exact : atser q11EdgeS004G035082P05AtanRatio = q11EdgeS004G035082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G035082P05AtanRatio q11EdgeS004G035082P05AtanDown q11EdgeS004G035082P05AtanUp q11EdgeS004G035082P05AtanH0 q11EdgeS004G035082P05AtanP6 q11EdgeS004G035082P05AtanSeries
    q11EdgeS004G035082P05AtanDown_exact q11EdgeS004G035082P05AtanUp_exact q11EdgeS004G035082P05AtanH0_exact q11EdgeS004G035082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P05AtanDown = N3.frac (19454991299) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G035082P05AtanUp = N3.frac (77819965197) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G035082P05AtanH0 = N3.frac (8518791349107882525655190925064833241498156858386599750813427137709536090175874432996262846372141210954101385281073293) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_15128fa45367233f
  have hBridge7 : q11EdgeS004G035082P05AtanP6 = N3.frac (2940170331273674223621735006714896253195572418263629824509902525389582163455797135850822331026504101138472225124129695644401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b2689a4971455c79
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (19454991299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19454991299 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G035082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (19454991299 : Int) * (8518791349107882525655190925064833241498156858386599750813427137709536090175874432996262846372141210954101385281073293 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (165733011574890325948935883721320091724232607404448473330270793136509499423698116473658852175686980975111365939007127584696277607 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanH0) = N3.frac (165733011574890325948935883721320091724232607404448473330270793136509499423698116473658852175686980975111365939007127584696277607) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19454991299 : Int) * (2940170331273674223621735006714896253195572418263629824509902525389582163455797135850822331026504101138472225124129695644401 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (57200988212507279608321434822922013179607562342643306923997050570792447575278129049086869412115535026036793133943112423709339653066899 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanP6) = N3.frac (57200988212507279608321434822922013179607562342643306923997050570792447575278129049086869412115535026036793133943112423709339653066899) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (57200988212507279608321434822922013179607562342643306923997050570792447575278129049086869412115535026036793133943112423709339653066899 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (57200988212507279608321434822922013179607562342643306923997050570792447575278129049086869412115535026036793133943112423709339653066899 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanP6) / (13 : Rat)) = N3.frac (57200988212507279608321434822922013179607562342643306923997050570792447575278129049086869412115535026036793133943112423709339653066899) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((165733011574890325948935883721320091724232607404448473330270793136509499423698116473658852175686980975111365939007127584696277607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (57200988212507279608321434822922013179607562342643306923997050570792447575278129049086869412115535026036793133943112423709339653066899 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (162791619944992079696381898035285426237365166196674316284505754129141849887269815417268815308274867659078200744999516181046465239035706091719515060333141 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanH0) - ((q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanP6) / (13 : Rat))) = N3.frac (162791619944992079696381898035285426237365166196674316284505754129141849887269815417268815308274867659078200744999516181046465239035706091719515060333141) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((165733011574890325948935883721320091724232607404448473330270793136509499423698116473658852175686980975111365939007127584696277607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (57200988212507279608321434822922013179607562342643306923997050570792447575278129049086869412115535026036793133943112423709339653066899 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (162791619944992476099230210710733111904908489046225650964912788647258833186830271008930511985709177831083226705657246616022883464804802397443310813943211 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanH0) + ((q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanP6) / (13 : Rat))) = N3.frac (162791619944992476099230210710733111904908489046225650964912788647258833186830271008930511985709177831083226705657246616022883464804802397443310813943211) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((77819965197 : Int) * 274877906944 - (19454991299 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G035082P05AtanUp - q11EdgeS004G035082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((162791619944992476099230210710733111904908489046225650964912788647258833186830271008930511985709177831083226705657246616022883464804802397443310813943211 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (162791619947087864920727529903359946524192659558223076570811044136883135652244152399846864590907787487364921413541057674311156103845830629786411433432491 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanH0) + ((q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G035082P05AtanUp - q11EdgeS004G035082P05AtanDown)) = N3.frac (162791619947087864920727529903359946524192659558223076570811044136883135652244152399846864590907787487364921413541057674311156103845830629786411433432491) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G035082P05AtanSeries.lo = N3.frac (162791619944992079696381898035285426237365166196674316284505754129141849887269815417268815308274867659078200744999516181046465239035706091719515060333141) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0362fa1fe21b9c80
  have hBridge52 : q11EdgeS004G035082P05AtanSeries.hi = N3.frac (162791619947087864920727529903359946524192659558223076570811044136883135652244152399846864590907787487364921413541057674311156103845830629786411433432491) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4aacff9061825ded
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (162791619944992079696381898035285426237365166196674316284505754129141849887269815417268815308274867659078200744999516181046465239035706091719515060333141 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (162791619944992079696381898035285426237365166196674316284505754129141849887269815417268815308274867659078200744999516181046465239035706091719515060333141 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanH0) - ((q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanP6) / (13 : Rat))) = q11EdgeS004G035082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (162791619947087864920727529903359946524192659558223076570811044136883135652244152399846864590907787487364921413541057674311156103845830629786411433432491 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (162791619947087864920727529903359946524192659558223076570811044136883135652244152399846864590907787487364921413541057674311156103845830629786411433432491 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanH0) + ((q11EdgeS004G035082P05AtanDown * q11EdgeS004G035082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G035082P05AtanUp - q11EdgeS004G035082P05AtanDown)) = q11EdgeS004G035082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7eef5240f2724fa9 : q11EdgeS004G035082P05AtanShifted.lo = N3.frac (156913436807091276090499009696066733656057419253380796443970455594786909885729268298212197165247836369980073564505010174405045752458599516598691835740841388481100736581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G035082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a690a506d591aa9 : q11EdgeS004G035082P05AtanShifted.hi = N3.frac (156913436807291145744834941115632189284827567567965170666331211398162529747809831048553024721124144206654327242969123362683425648792970358928688003161389302285880956859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G035082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P05AtanShifted_exact : atanS q11EdgeS004G035082P05AtanReduced = q11EdgeS004G035082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G035082P05AtanReduced q11EdgeS004G035082P05AtanRatio q11EdgeS004G035082P05AtanIndex q11EdgeS004G035082P05AtanSeries q11EdgeS004G035082P05AtanShifted
    q11EdgeS004G035082P05AtanIndex_exact q11EdgeS004G035082P05AtanRatio_exact q11EdgeS004G035082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G035082P05AtanSeries.lo = N3.frac (162791619944992079696381898035285426237365166196674316284505754129141849887269815417268815308274867659078200744999516181046465239035706091719515060333141) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0362fa1fe21b9c80
  have hBridge9 : q11EdgeS004G035082P05AtanSeries.hi = N3.frac (162791619947087864920727529903359946524192659558223076570811044136883135652244152399846864590907787487364921413541057674311156103845830629786411433432491) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4aacff9061825ded
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (162791619944992079696381898035285426237365166196674316284505754129141849887269815417268815308274867659078200744999516181046465239035706091719515060333141 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (156913436807091276090499009696066733656057419253380796443970455594786909885729268298212197165247836369980073564505010174405045752458599516598691835740841388481100736581 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G035082P05AtanSeries.lo) = N3.frac (156913436807091276090499009696066733656057419253380796443970455594786909885729268298212197165247836369980073564505010174405045752458599516598691835740841388481100736581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (162791619947087864920727529903359946524192659558223076570811044136883135652244152399846864590907787487364921413541057674311156103845830629786411433432491 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (156913436807291145744834941115632189284827567567965170666331211398162529747809831048553024721124144206654327242969123362683425648792970358928688003161389302285880956859 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G035082P05AtanSeries.hi) = N3.frac (156913436807291145744834941115632189284827567567965170666331211398162529747809831048553024721124144206654327242969123362683425648792970358928688003161389302285880956859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G035082P05AtanShifted.lo = N3.frac (156913436807091276090499009696066733656057419253380796443970455594786909885729268298212197165247836369980073564505010174405045752458599516598691835740841388481100736581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7eef5240f2724fa9
  have hBridge21 : q11EdgeS004G035082P05AtanShifted.hi = N3.frac (156913436807291145744834941115632189284827567567965170666331211398162529747809831048553024721124144206654327242969123362683425648792970358928688003161389302285880956859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7a690a506d591aa9
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (156913436807091276090499009696066733656057419253380796443970455594786909885729268298212197165247836369980073564505010174405045752458599516598691835740841388481100736581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (156913436807091276090499009696066733656057419253380796443970455594786909885729268298212197165247836369980073564505010174405045752458599516598691835740841388481100736581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G035082P05AtanSeries.lo) = q11EdgeS004G035082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (156913436807291145744834941115632189284827567567965170666331211398162529747809831048553024721124144206654327242969123362683425648792970358928688003161389302285880956859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (156913436807291145744834941115632189284827567567965170666331211398162529747809831048553024721124144206654327242969123362683425648792970358928688003161389302285880956859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G035082P05AtanSeries.hi) = q11EdgeS004G035082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G035082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_601fc6f6edf1c7d3 : q11EdgeS004G035082P05AtanPositive.lo = N3.frac (156913436807091276090499009696066733656057419253380796443970455594786909885729268298212197165247836369980073564505010174405045752458599516598691835740841388481100736581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G035082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_46d4f920e6ac5070 : q11EdgeS004G035082P05AtanPositive.hi = N3.frac (156913436807291145744834941115632189284827567567965170666331211398162529747809831048553024721124144206654327242969123362683425648792970358928688003161389302285880956859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G035082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P05AtanPositive_exact : atanP q11EdgeS004G035082P05AtanMagnitude = q11EdgeS004G035082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G035082P05AtanMagnitude q11EdgeS004G035082P05AtanReduced q11EdgeS004G035082P05AtanShifted q11EdgeS004G035082P05AtanPositive
    q11EdgeS004G035082P05AtanReduced_exact q11EdgeS004G035082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P05AtanMagnitude = N3.frac (458295226202425477) (528728009687500000) := rfl
  have hInt5 : 0 < (528728009687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 528728009687499999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (458295226202425477 : Int) * 1 ≤ (1 : Int) * 528728009687500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70432783485074523 rfl
  have hBridge8 : q11EdgeS004G035082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082P05AtanShifted.lo = N3.frac (156913436807091276090499009696066733656057419253380796443970455594786909885729268298212197165247836369980073564505010174405045752458599516598691835740841388481100736581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7eef5240f2724fa9
  have hBridge10 : q11EdgeS004G035082P05AtanShifted.hi = N3.frac (156913436807291145744834941115632189284827567567965170666331211398162529747809831048553024721124144206654327242969123362683425648792970358928688003161389302285880956859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7a690a506d591aa9
  have hBridge11 : q11EdgeS004G035082P05AtanPositive.lo = N3.frac (156913436807091276090499009696066733656057419253380796443970455594786909885729268298212197165247836369980073564505010174405045752458599516598691835740841388481100736581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_601fc6f6edf1c7d3
  have hBridge12 : q11EdgeS004G035082P05AtanPositive.hi = N3.frac (156913436807291145744834941115632189284827567567965170666331211398162529747809831048553024721124144206654327242969123362683425648792970358928688003161389302285880956859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_46d4f920e6ac5070
  have hInt13 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (156913436807091276090499009696066733656057419253380796443970455594786909885729268298212197165247836369980073564505010174405045752458599516598691835740841388481100736581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (156913436807091276090499009696066733656057419253380796443970455594786909885729268298212197165247836369980073564505010174405045752458599516598691835740841388481100736581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G035082P05AtanShifted.lo = q11EdgeS004G035082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (156913436807291145744834941115632189284827567567965170666331211398162529747809831048553024721124144206654327242969123362683425648792970358928688003161389302285880956859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (156913436807291145744834941115632189284827567567965170666331211398162529747809831048553024721124144206654327242969123362683425648792970358928688003161389302285880956859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G035082P05AtanShifted.hi = q11EdgeS004G035082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G035082P05AtanValue_exact : atanI q11EdgeS004G035082P05AtanArgument = q11EdgeS004G035082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G035082P05AtanArgument q11EdgeS004G035082P05AtanMagnitude q11EdgeS004G035082P05AtanPositive q11EdgeS004G035082P05AtanValue
    q11EdgeS004G035082P05AtanMagnitude_exact q11EdgeS004G035082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P05AtanArgument = N3.frac (458295226202425477) (528728009687500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (528728009687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 528728009687499999 rfl
  have hInt7 : (0 : Int) * 528728009687500000 ≤ (458295226202425477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 458295226202425477 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G035082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082P05AtanPositive.lo = N3.frac (156913436807091276090499009696066733656057419253380796443970455594786909885729268298212197165247836369980073564505010174405045752458599516598691835740841388481100736581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_601fc6f6edf1c7d3
  have hBridge10 : q11EdgeS004G035082P05AtanPositive.hi = N3.frac (156913436807291145744834941115632189284827567567965170666331211398162529747809831048553024721124144206654327242969123362683425648792970358928688003161389302285880956859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_46d4f920e6ac5070
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (785227363176 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (156913436807091276090499009696066733656057419253380796443970455594786909885729268298212197165247836369980073564505010174405045752458599516598691835740841388481100736581 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 159312815013162057275818516595685519850881319097576210025652274491209578299954913775696745242948524022556634476290547306212086466525130106822197004687047090407898873856 rfl
  have hInt13 : (156913436807091276090499009696066733656057419253380796443970455594786909885729268298212197165247836369980073564505010174405045752458599516598691835740841388481100736581 : Int) * 1099511627776 < ((785227363176 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 60404627875875239696969057179366318027939936115460704803176983706173031036195621159176986651574906978840871949277829769296435509214777411336929523312952909592101126143 rfl
  have hBridge14 : (rdn q11EdgeS004G035082P05AtanPositive.lo) = N3.frac (785227363176) 1099511627776 := root129_rdn_cert (785227363176 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((785227363178 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (156913436807291145744834941115632189284827567567965170666331211398162529747809831048553024721124144206654327242969123362683425648792970358928688003161389302285880956859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 159354381106051171754547475788801032297668286006748086067989406403023136641159183593297836962998905299191935294992813077421784917871553181071126333981888578199522115583 rfl
  have hInt17 : (156913436807291145744834941115632189284827567567965170666331211398162529747809831048553024721124144206654327242969123362683425648792970358928688003161389302285880956859 : Int) * 1099511627776 ≤ (785227363178 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 60363061782986125218240097986250805581152969206288828760839851794359472694991351341575894931524525702205571130575563998086737057868354337088000194018111421800477884416 rfl
  have hBridge18 : (rup q11EdgeS004G035082P05AtanPositive.hi) = N3.frac (785227363178) 1099511627776 := root129_rup_cert (785227363178 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G035082P05AtanValue.lo = N3.frac (98153420397) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G035082P05AtanValue.hi = N3.frac (392613681589) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (785227363176 : Int) * 137438953472 = (98153420397 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G035082P05AtanPositive.lo) = q11EdgeS004G035082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (785227363178 : Int) * 549755813888 = (392613681589 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G035082P05AtanPositive.hi) = q11EdgeS004G035082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G035082P05 : EV := ⟨⟨((12809927349 : Rat) / 137438953472), ((102479418795 : Rat) / 1099511627776)⟩, ⟨((622941265331 : Rat) / 2199023255552), ((622941265333 : Rat) / 2199023255552)⟩, ⟨((98153420397 : Rat) / 137438953472), ((392613681589 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G035082P05AtU_exact : edge q11EdgeS004G035082P05U q11EdgeS004G035082Y = q11EdgeS004G035082P05 := by
  refine q11Edge082_exact q11EdgeS004G035082P05U q11EdgeS004G035082Y q11EdgeS004G035082P05LogArgument q11EdgeS004G035082P05AtanArgument q11EdgeS004G035082P05LogValue q11EdgeS004G035082P05AtanValue q11EdgeS004G035082P05
    q11EdgeS004G035082P05LogArgument_exact q11EdgeS004G035082P05AtanArgument_exact q11EdgeS004G035082P05LogValue_exact q11EdgeS004G035082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P05U = N3.frac (458295226202425477) (527093882947302500) := rfl
  have hBridge5 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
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
  have hInt17 : 0 < (527093882947302500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 527093882947302499 rfl
  have hInt18 : (0 : Int) * 527093882947302500 ≤ (458295226202425477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 458295226202425477 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G035082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (210837553178921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210837553178920 rfl
  have hInt22 : (0 : Int) * 210837553178921 ≤ (211491203875000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211491203875000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G035082P05LogValue.lo = N3.frac (622941265331) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G035082P05LogValue.hi = N3.frac (622941265333) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (622941265331 : Int) * (2199023255552 : Int) = (622941265331 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P05LogValue.lo) = N3.frac (622941265331) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (622941265333 : Int) * (2199023255552 : Int) = (622941265333 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P05LogValue.hi) = N3.frac (622941265333) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G035082P05AtanValue.lo = N3.frac (98153420397) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G035082P05AtanValue.hi = N3.frac (392613681589) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((622941265331 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1576081990221 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1576081990221) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (527093882947302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (458295226202425477 : Int) * (-1576081990221 : Int) * (1159091706460321960406548480000 : Int) = (-722310852221902133607595260417 : Int) * 527093882947302500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P05LogValue.lo) - (1 : Rat))) = N3.frac (-722310852221902133607595260417) (1159091706460321960406548480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (3622161582688506126270464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (211491203875000 : Int) * (98153420397 : Int) * (3622161582688506126270464 : Int) = (2594823130526313804796875 : Int) * 210837553178921 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G035082Y * q11EdgeS004G035082P05AtanValue.lo) = N3.frac (2594823130526313804796875) (3622161582688506126270464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (3622161582688506126270464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-722310852221902133607595260417 : Int) * 3622161582688506126270464 + (2594823130526313804796875 : Int) * 1159091706460321960406548480000) * (1159091706460321960406548480000 : Int) = (108032549546518283927404739583 : Int) * 1159091706460321960406548480000 * 3622161582688506126270464 := rfl
  have hBridge57 : ((q11EdgeS004G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P05AtanValue.lo)) = N3.frac (108032549546518283927404739583) (1159091706460321960406548480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((622941265333 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1576081990219 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1576081990219) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (527093882947302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (458295226202425477 : Int) * (-1576081990219 : Int) * (1159091706460321960406548480000 : Int) = (-722310852220985543155190409463 : Int) * 527093882947302500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P05LogValue.hi) - (1 : Rat))) = N3.frac (-722310852220985543155190409463) (1159091706460321960406548480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (14488646330754024505081856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (211491203875000 : Int) * (392613681589 : Int) * (14488646330754024505081856 : Int) = (10379292522131691619671875 : Int) * 210837553178921 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G035082Y * q11EdgeS004G035082P05AtanValue.hi) = N3.frac (10379292522131691619671875) (14488646330754024505081856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (14488646330754024505081856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-722310852220985543155190409463 : Int) * 14488646330754024505081856 + (10379292522131691619671875 : Int) * 1159091706460321960406548480000) * (1159091706460321960406548480000 : Int) = (108032549549549786418559590537 : Int) * 1159091706460321960406548480000 * 14488646330754024505081856 := rfl
  have hBridge77 : ((q11EdgeS004G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P05AtanValue.hi)) = N3.frac (108032549549549786418559590537) (1159091706460321960406548480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1159091706460321960406548480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (102479418792 : Int) * 1159091706460321960406548480000 ≤ (108032549546518283927404739583 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2422882709799172910673297408 rfl
  have hInt80 : (108032549546518283927404739583 : Int) * 1099511627776 < ((102479418792 : Int)+1) * 1159091706460321960406548480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1156668823750522787495875182591 rfl
  have hBridge81 : (rdn ((q11EdgeS004G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P05AtanValue.lo))) = N3.frac (102479418792) 1099511627776 := root129_rdn_cert (102479418792 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1159091706460321960406548480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((102479418795 : Int)-1) * 1159091706460321960406548480000 < (108032549549549786418559590537 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1017411708445824466608782835711 rfl
  have hInt84 : (108032549549549786418559590537 : Int) * 1099511627776 ≤ (102479418795 : Int) * 1159091706460321960406548480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141679998014497493797765644288 rfl
  have hBridge85 : (rup ((q11EdgeS004G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P05AtanValue.hi))) = N3.frac (102479418795) 1099511627776 := root129_rup_cert (102479418795 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G035082P05.g.lo = N3.frac (12809927349) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (102479418792 : Int) * 137438953472 = (12809927349 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P05AtanValue.lo))) = q11EdgeS004G035082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G035082P05.g.hi = N3.frac (102479418795) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (102479418795 : Int) * 1099511627776 = (102479418795 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P05AtanValue.hi))) = q11EdgeS004G035082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G035082P05.l.lo = N3.frac (622941265331) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (622941265331 : Int) * 2199023255552 = (622941265331 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P05LogValue.lo) = q11EdgeS004G035082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G035082P05.l.hi = N3.frac (622941265333) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (622941265333 : Int) * 2199023255552 = (622941265333 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P05LogValue.hi) = q11EdgeS004G035082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G035082P05.a.lo = N3.frac (98153420397) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (98153420397 : Int) * 137438953472 = (98153420397 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G035082P05AtanValue.lo = q11EdgeS004G035082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G035082P05.a.hi = N3.frac (392613681589) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (392613681589 : Int) * 549755813888 = (392613681589 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G035082P05AtanValue.hi = q11EdgeS004G035082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G035082P05_exact : edge (q11EdgeS004G035082X - pinnedEdge 5) q11EdgeS004G035082Y = q11EdgeS004G035082P05 := by
  rw [q11EdgeS004G035082P05U_exact]
  exact q11EdgeS004G035082P05AtU_exact

end Li2Lean.P0.Q11Data
end
