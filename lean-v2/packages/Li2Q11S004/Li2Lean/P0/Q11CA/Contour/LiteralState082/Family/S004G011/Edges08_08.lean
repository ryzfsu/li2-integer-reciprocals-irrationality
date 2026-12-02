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
def q11EdgeS004G011082P08U : Rat := ((5033591385458958664159 : Rat) / 5534501224497244205000)
def q11EdgeS004G011082P08LogArgument : Rat := ((39351931592696630658376844395836613751177281 : Rat) / 30630703803961495498646065639406082025000000)
def q11EdgeS004G011082P08AtanArgument : Rat := ((5033591385458958664159 : Rat) / 3743646532050000000000)
theorem q11EdgeS004G011082P08U_exact : q11EdgeS004G011082X - pinnedEdge 8 = q11EdgeS004G011082P08U := by
  have hBridge1 : q11EdgeS004G011082X = N3.frac (11951717916080513920409) (5534501224497244205000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11951717916080513920409 : Int) * 32 - (40 : Int) * 5534501224497244205000) * (5534501224497244205000 : Int) = (5033591385458958664159 : Int) * 5534501224497244205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G011082X - pinnedEdge 8) = N3.frac (5033591385458958664159) (5534501224497244205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G011082P08U = N3.frac (5033591385458958664159) (5534501224497244205000) := rfl
  have hInt9 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5033591385458958664159 : Int) * 5534501224497244205000 = (5033591385458958664159 : Int) * 5534501224497244205000 := rfl
  have hBridge12 : (q11EdgeS004G011082X - pinnedEdge 8) = q11EdgeS004G011082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G011082P08LogArgument_exact : q11EdgeS004G011082P08U ^ 2 + q11EdgeS004G011082Y ^ 2 = q11EdgeS004G011082P08LogArgument := by
  have hBridge1 : q11EdgeS004G011082P08U = N3.frac (5033591385458958664159) (5534501224497244205000) := rfl
  have hInt2 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5033591385458958664159 : Int) * (5033591385458958664159 : Int) * (30630703803961495498646065639406082025000000 : Int) = (25337042235766638981174344395836613751177281 : Int) * 5534501224497244205000 * 5534501224497244205000 := rfl
  have hBridge6 : (q11EdgeS004G011082P08U * q11EdgeS004G011082P08U) = N3.frac (25337042235766638981174344395836613751177281) (30630703803961495498646065639406082025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P08U ^ 2) = (q11EdgeS004G011082P08U * q11EdgeS004G011082P08U) := pow_two q11EdgeS004G011082P08U
  have hBridge8 : (q11EdgeS004G011082P08U ^ 2) = N3.frac (25337042235766638981174344395836613751177281) (30630703803961495498646065639406082025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082Y = N3.frac (748729306410000000) (1106900244899448841) := rfl
  have hInt10 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1225228152158459819945842625576243281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (748729306410000000 : Int) * (748729306410000000 : Int) * (1225228152158459819945842625576243281 : Int) = (560595574277199667088100000000000000 : Int) * 1106900244899448841 * 1106900244899448841 := rfl
  have hBridge14 : (q11EdgeS004G011082Y * q11EdgeS004G011082Y) = N3.frac (560595574277199667088100000000000000) (1225228152158459819945842625576243281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G011082Y ^ 2) = (q11EdgeS004G011082Y * q11EdgeS004G011082Y) := pow_two q11EdgeS004G011082Y
  have hBridge16 : (q11EdgeS004G011082Y ^ 2) = N3.frac (560595574277199667088100000000000000) (1225228152158459819945842625576243281) := hBridge15.trans hBridge14
  have hInt17 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1225228152158459819945842625576243281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25337042235766638981174344395836613751177281 : Int) * 1225228152158459819945842625576243281 + (560595574277199667088100000000000000 : Int) * 30630703803961495498646065639406082025000000) * (30630703803961495498646065639406082025000000 : Int) = (39351931592696630658376844395836613751177281 : Int) * 30630703803961495498646065639406082025000000 * 1225228152158459819945842625576243281 := rfl
  have hBridge21 : ((q11EdgeS004G011082P08U ^ 2) + (q11EdgeS004G011082Y ^ 2)) = N3.frac (39351931592696630658376844395836613751177281) (30630703803961495498646065639406082025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G011082P08LogArgument = N3.frac (39351931592696630658376844395836613751177281) (30630703803961495498646065639406082025000000) := rfl
  have hInt23 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39351931592696630658376844395836613751177281 : Int) * 30630703803961495498646065639406082025000000 = (39351931592696630658376844395836613751177281 : Int) * 30630703803961495498646065639406082025000000 := rfl
  have hBridge26 : ((q11EdgeS004G011082P08U ^ 2) + (q11EdgeS004G011082Y ^ 2)) = q11EdgeS004G011082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G011082P08AtanArgument_exact : q11EdgeS004G011082P08U / q11EdgeS004G011082Y = q11EdgeS004G011082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G011082P08U = N3.frac (5033591385458958664159) (5534501224497244205000) := rfl
  have hBridge2 : q11EdgeS004G011082Y = N3.frac (748729306410000000) (1106900244899448841) := rfl
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (748729306410000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5033591385458958664159 : Int) * 1106900244899448841 * (3743646532050000000000 : Int) = (5033591385458958664159 : Int) * 5534501224497244205000 * (748729306410000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G011082P08U / q11EdgeS004G011082Y) = N3.frac (5033591385458958664159) (3743646532050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G011082P08AtanArgument = N3.frac (5033591385458958664159) (3743646532050000000000) := rfl
  have hInt10 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5033591385458958664159 : Int) * 3743646532050000000000 = (5033591385458958664159 : Int) * 3743646532050000000000 := rfl
  have hBridge13 : (q11EdgeS004G011082P08U / q11EdgeS004G011082Y) = q11EdgeS004G011082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G011082P08LogK : Int := 0
def q11EdgeS004G011082P08LogDown : Rat := ((706283254843 : Rat) / 549755813888)
def q11EdgeS004G011082P08LogUp : Rat := ((1412566509687 : Rat) / 1099511627776)
def q11EdgeS004G011082P08LogY : Rat := ((156527440955 : Rat) / 1256039068731)
theorem q11EdgeS004G011082P08LogK_exact : logRed q11EdgeS004G011082P08LogArgument = q11EdgeS004G011082P08LogK := by
  have hBridge1 : q11EdgeS004G011082P08LogArgument = N3.frac (39351931592696630658376844395836613751177281) (30630703803961495498646065639406082025000000) := rfl
  have hInt2 : (30630703803961495498646065639406082025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-14377374434898781029860774426045397640570879 : Int) * 39351931592696630658376844395836613751177281 + (18470925737316872202765902597221655702128847 : Int) * 30630703803961495498646065639406082025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G011082P08LogArgument.num = (39351931592696630658376844395836613751177281 : Int) ∧ q11EdgeS004G011082P08LogArgument.den = (30630703803961495498646065639406082025000000 : Nat) := N3.canonical hInt2 (-14377374434898781029860774426045397640570879) (18470925737316872202765902597221655702128847) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 39351931592696630658376844395836613751177281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (39351931592696630658376844395836613751177281 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 39351931592696630658376844395836613751177281 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 30630703803961495498646065639406082025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (30630703803961495498646065639406082025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 30630703803961495498646065639406082025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39351931592696630658376844395836613751177281 : Int) * 1 * (30630703803961495498646065639406082025000000 : Int) = (39351931592696630658376844395836613751177281 : Int) * 30630703803961495498646065639406082025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G011082P08LogArgument / pow2z (0 : Int)) = N3.frac (39351931592696630658376844395836613751177281) (30630703803961495498646065639406082025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (39351931592696630658376844395836613751177281 : Int) * 3 ≤ (4 : Int) * 30630703803961495498646065639406082025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4467020437756090019453729370114486846468157 rfl
  have hBridge42 : (q11EdgeS004G011082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (30630703803961495498646065639406082025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30630703803961495498646065639406082024999999 rfl
  have hInt45 : (2 : Int) * 30630703803961495498646065639406082025000000 ≤ (39351931592696630658376844395836613751177281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56794387170166900977838401908697677203531843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G011082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G011082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G011082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 39351931592696630658376844395836613751177281 : Int) - (Nat.log2 30630703803961495498646065639406082025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G011082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G011082P08LogDown_exact : rdn (q11EdgeS004G011082P08LogArgument / pow2z q11EdgeS004G011082P08LogK) = q11EdgeS004G011082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G011082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G011082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G011082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P08LogArgument = N3.frac (39351931592696630658376844395836613751177281) (30630703803961495498646065639406082025000000) := rfl
  have hInt10 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39351931592696630658376844395836613751177281 : Int) * 1 * (30630703803961495498646065639406082025000000 : Int) = (39351931592696630658376844395836613751177281 : Int) * 30630703803961495498646065639406082025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P08LogArgument / pow2z q11EdgeS004G011082P08LogK) = N3.frac (39351931592696630658376844395836613751177281) (30630703803961495498646065639406082025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (30630703803961495498646065639406082025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1412566509686 : Int) * 30630703803961495498646065639406082025000000 ≤ (39351931592696630658376844395836613751177281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28099732083317672780675314842244674509757056 rfl
  have hInt18 : (39351931592696630658376844395836613751177281 : Int) * 1099511627776 < ((1412566509686 : Int)+1) * 30630703803961495498646065639406082025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2530971720643822717970750797161407515242943 rfl
  have hBridge19 : (rdn (q11EdgeS004G011082P08LogArgument / pow2z q11EdgeS004G011082P08LogK)) = N3.frac (1412566509686) 1099511627776 := root129_rdn_cert (1412566509686 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G011082P08LogDown = N3.frac (706283254843) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1412566509686 : Int) * 549755813888 = (706283254843 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G011082P08LogArgument / pow2z q11EdgeS004G011082P08LogK)) = q11EdgeS004G011082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G011082P08LogUp_exact : rup (q11EdgeS004G011082P08LogArgument / pow2z q11EdgeS004G011082P08LogK) = q11EdgeS004G011082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G011082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G011082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G011082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P08LogArgument = N3.frac (39351931592696630658376844395836613751177281) (30630703803961495498646065639406082025000000) := rfl
  have hInt10 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39351931592696630658376844395836613751177281 : Int) * 1 * (30630703803961495498646065639406082025000000 : Int) = (39351931592696630658376844395836613751177281 : Int) * 30630703803961495498646065639406082025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P08LogArgument / pow2z q11EdgeS004G011082P08LogK) = N3.frac (39351931592696630658376844395836613751177281) (30630703803961495498646065639406082025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (30630703803961495498646065639406082025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1412566509687 : Int)-1) * 30630703803961495498646065639406082025000000 < (39351931592696630658376844395836613751177281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28099732083317672780675314842244674509757055 rfl
  have hInt18 : (39351931592696630658376844395836613751177281 : Int) * 1099511627776 ≤ (1412566509687 : Int) * 30630703803961495498646065639406082025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2530971720643822717970750797161407515242944 rfl
  have hBridge19 : (rup (q11EdgeS004G011082P08LogArgument / pow2z q11EdgeS004G011082P08LogK)) = N3.frac (1412566509687) 1099511627776 := root129_rup_cert (1412566509687 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G011082P08LogUp = N3.frac (1412566509687) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1412566509687 : Int) * 1099511627776 = (1412566509687 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G011082P08LogArgument / pow2z q11EdgeS004G011082P08LogK)) = q11EdgeS004G011082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G011082P08LogY_exact : logCoordinate q11EdgeS004G011082P08LogDown = q11EdgeS004G011082P08LogY := by
  have hBridge1 : q11EdgeS004G011082P08LogDown = N3.frac (706283254843) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((706283254843 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (156527440955 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G011082P08LogDown - (1 : Rat)) = N3.frac (156527440955) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((706283254843 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1256039068731 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G011082P08LogDown + (1 : Rat)) = N3.frac (1256039068731) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (156527440955 : Int) * 549755813888 * (1256039068731 : Int) = (156527440955 : Int) * 549755813888 * (1256039068731 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G011082P08LogDown - (1 : Rat)) / (q11EdgeS004G011082P08LogDown + (1 : Rat))) = N3.frac (156527440955) (1256039068731) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G011082P08LogDown = ((q11EdgeS004G011082P08LogDown - (1 : Rat)) / (q11EdgeS004G011082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G011082P08LogDown = N3.frac (156527440955) (1256039068731) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G011082P08LogY = N3.frac (156527440955) (1256039068731) := rfl
  have hInt23 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (156527440955 : Int) * 1256039068731 = (156527440955 : Int) * 1256039068731 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G011082P08LogDown = q11EdgeS004G011082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G011082P08LogH0 : Rat := ((252153175887424687333243826087588749914611175716740378372935654058928069653301830802271140652332959245213665339787726516884 : Rat) / 250842403035780016456253655730124810515019466829884448020101394530867136766611792923896007664782335537794516469798677533559)
def q11EdgeS004G011082P08LogH1 : Rat := ((53499098963410693848977139080494473534629270226251128173675680494068376401503763084852772597190693 : Rat) / 158999096387061314565237914726997797394970347132235749190785171246023906677230202129169097460984719)
def q11EdgeS004G011082P08LogH2 : Rat := ((101914908299576430305421077301435524075189130072136421505736164011104623904 : Rat) / 503916250720496965300455586492611541296800373821198222805818922071594971395)
def q11EdgeS004G011082P08LogH3 : Rat := ((9237709123537593150117553540326066499406607924077 : Rat) / 63882523488571638248687053084824292667139492778239)
def q11EdgeS004G011082P08LogH4 : Rat := ((650906782293048306046748 : Rat) / 5784658521321671720484657)
def q11EdgeS004G011082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G011082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G011082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G011082P08LogP1 : Rat := ((24500839771921011312025 : Rat) / 1577634142178637741950361)
def q11EdgeS004G011082P08LogP2 : Rat := ((600291149529346433608254282929428011909600625 : Rat) / 2488929486567726165533261808499647766252188030321)
def q11EdgeS004G011082P08LogP3 : Rat := ((14707637271120793971411146389136709052466862703458105472325010015625 : Rat) / 3926620135484391937406147427215154867247795120684661476408978613544895881)
def q11EdgeS004G011082P08LogP4 : Rat := ((360349464203264158979710005541532813785303976995986129570000833454485221223587047000390625 : Rat) / 6194769989106284983061217456896018080323520018139055163277344334260671688723254628409185615363041)
def q11EdgeS004G011082P08LogP5 : Rat := ((8828864484341761267162299780168178453850339892361718893249559152158766943186853751147725159570171985218759765625 : Rat) / 9773080637757662978815077495978888721364394811553939533250703683020797536361498425606337960965545540433552589732416007801)
def q11EdgeS004G011082P08LogP6 : Rat := ((216314594098861515273091961378937539999870758829578898834907166297184565018435156423931444293850550239567639986080867510256562744140625 : Rat) / 15418345688391464494535911869987029204874475206906057673352558451232469510788273701329117424389330704130910233011228958640666004578497627130766161)
theorem q11EdgeS004G011082P08LogH6_exact : hsum (q11EdgeS004G011082P08LogY ^ 2) 6 0 = q11EdgeS004G011082P08LogH6 := by
  have hBridge1 : q11EdgeS004G011082P08LogY = N3.frac (156527440955) (1256039068731) := rfl
  have hInt2 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156527440955 : Int) * (156527440955 : Int) * (1577634142178637741950361 : Int) = (24500839771921011312025 : Int) * 1256039068731 * 1256039068731 := rfl
  have hBridge6 : (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogY) = N3.frac (24500839771921011312025) (1577634142178637741950361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P08LogY ^ 2) = (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogY) := pow_two q11EdgeS004G011082P08LogY
  have hBridge8 : (q11EdgeS004G011082P08LogY ^ 2) = N3.frac (24500839771921011312025) (1577634142178637741950361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G011082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G011082P08LogH5_exact : hsum (q11EdgeS004G011082P08LogY ^ 2) 5 1 = q11EdgeS004G011082P08LogH5 := by
  have hBridge1 : q11EdgeS004G011082P08LogY = N3.frac (156527440955) (1256039068731) := rfl
  have hInt2 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156527440955 : Int) * (156527440955 : Int) * (1577634142178637741950361 : Int) = (24500839771921011312025 : Int) * 1256039068731 * 1256039068731 := rfl
  have hBridge6 : (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogY) = N3.frac (24500839771921011312025) (1577634142178637741950361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P08LogY ^ 2) = (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogY) := pow_two q11EdgeS004G011082P08LogY
  have hBridge8 : (q11EdgeS004G011082P08LogY ^ 2) = N3.frac (24500839771921011312025) (1577634142178637741950361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24500839771921011312025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1577634142178637741950361 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G011082P08LogY ^ 2) * q11EdgeS004G011082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G011082P08LogY ^ 2) * q11EdgeS004G011082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G011082P08LogY ^ 2) * q11EdgeS004G011082P08LogH6)) = q11EdgeS004G011082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P08LogY ^ 2) 5 0 q11EdgeS004G011082P08LogH6 q11EdgeS004G011082P08LogH5 q11EdgeS004G011082P08LogH6_exact hBridge32
theorem q11EdgeS004G011082P08LogH4_exact : hsum (q11EdgeS004G011082P08LogY ^ 2) 4 2 = q11EdgeS004G011082P08LogH4 := by
  have hBridge1 : q11EdgeS004G011082P08LogY = N3.frac (156527440955) (1256039068731) := rfl
  have hInt2 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156527440955 : Int) * (156527440955 : Int) * (1577634142178637741950361 : Int) = (24500839771921011312025 : Int) * 1256039068731 * 1256039068731 := rfl
  have hBridge6 : (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogY) = N3.frac (24500839771921011312025) (1577634142178637741950361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P08LogY ^ 2) = (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogY) := pow_two q11EdgeS004G011082P08LogY
  have hBridge8 : (q11EdgeS004G011082P08LogY ^ 2) = N3.frac (24500839771921011312025) (1577634142178637741950361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P08LogH4 = N3.frac (650906782293048306046748) (5784658521321671720484657) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17353975563965015161453971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24500839771921011312025 : Int) * (1 : Int) * (17353975563965015161453971 : Int) = (24500839771921011312025 : Int) * 1577634142178637741950361 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G011082P08LogY ^ 2) * q11EdgeS004G011082P08LogH5) = N3.frac (24500839771921011312025) (17353975563965015161453971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17353975563965015161453971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5784658521321671720484657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17353975563965015161453971 + (24500839771921011312025 : Int) * 9) * (5784658521321671720484657 : Int) = (650906782293048306046748 : Int) * 9 * 17353975563965015161453971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G011082P08LogY ^ 2) * q11EdgeS004G011082P08LogH5)) = N3.frac (650906782293048306046748) (5784658521321671720484657) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5784658521321671720484657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5784658521321671720484657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (650906782293048306046748 : Int) * 5784658521321671720484657 = (650906782293048306046748 : Int) * 5784658521321671720484657 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G011082P08LogY ^ 2) * q11EdgeS004G011082P08LogH5)) = q11EdgeS004G011082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P08LogY ^ 2) 4 1 q11EdgeS004G011082P08LogH5 q11EdgeS004G011082P08LogH4 q11EdgeS004G011082P08LogH5_exact hBridge32
theorem q11EdgeS004G011082P08LogH3_exact : hsum (q11EdgeS004G011082P08LogY ^ 2) 3 3 = q11EdgeS004G011082P08LogH3 := by
  have hBridge1 : q11EdgeS004G011082P08LogY = N3.frac (156527440955) (1256039068731) := rfl
  have hInt2 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156527440955 : Int) * (156527440955 : Int) * (1577634142178637741950361 : Int) = (24500839771921011312025 : Int) * 1256039068731 * 1256039068731 := rfl
  have hBridge6 : (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogY) = N3.frac (24500839771921011312025) (1577634142178637741950361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P08LogY ^ 2) = (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogY) := pow_two q11EdgeS004G011082P08LogY
  have hBridge8 : (q11EdgeS004G011082P08LogY ^ 2) = N3.frac (24500839771921011312025) (1577634142178637741950361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P08LogH3 = N3.frac (9237709123537593150117553540326066499406607924077) (63882523488571638248687053084824292667139492778239) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P08LogH4 = N3.frac (650906782293048306046748) (5784658521321671720484657) := rfl
  have hInt19 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5784658521321671720484657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9126074784081662606955293297832041809591356111177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24500839771921011312025 : Int) * (650906782293048306046748 : Int) * (9126074784081662606955293297832041809591356111177 : Int) = (15947762779418649023180034642003527116464544700 : Int) * 1577634142178637741950361 * 5784658521321671720484657 := rfl
  have hBridge23 : ((q11EdgeS004G011082P08LogY ^ 2) * q11EdgeS004G011082P08LogH4) = N3.frac (15947762779418649023180034642003527116464544700) (9126074784081662606955293297832041809591356111177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9126074784081662606955293297832041809591356111177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (63882523488571638248687053084824292667139492778239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9126074784081662606955293297832041809591356111177 + (15947762779418649023180034642003527116464544700 : Int) * 7) * (63882523488571638248687053084824292667139492778239 : Int) = (9237709123537593150117553540326066499406607924077 : Int) * 7 * 9126074784081662606955293297832041809591356111177 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G011082P08LogY ^ 2) * q11EdgeS004G011082P08LogH4)) = N3.frac (9237709123537593150117553540326066499406607924077) (63882523488571638248687053084824292667139492778239) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63882523488571638248687053084824292667139492778239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (63882523488571638248687053084824292667139492778239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9237709123537593150117553540326066499406607924077 : Int) * 63882523488571638248687053084824292667139492778239 = (9237709123537593150117553540326066499406607924077 : Int) * 63882523488571638248687053084824292667139492778239 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G011082P08LogY ^ 2) * q11EdgeS004G011082P08LogH4)) = q11EdgeS004G011082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P08LogY ^ 2) 3 2 q11EdgeS004G011082P08LogH4 q11EdgeS004G011082P08LogH3 q11EdgeS004G011082P08LogH4_exact hBridge32
theorem q11EdgeS004G011082P08LogH2_exact : hsum (q11EdgeS004G011082P08LogY ^ 2) 2 4 = q11EdgeS004G011082P08LogH2 := by
  have hBridge1 : q11EdgeS004G011082P08LogY = N3.frac (156527440955) (1256039068731) := rfl
  have hInt2 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156527440955 : Int) * (156527440955 : Int) * (1577634142178637741950361 : Int) = (24500839771921011312025 : Int) * 1256039068731 * 1256039068731 := rfl
  have hBridge6 : (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogY) = N3.frac (24500839771921011312025) (1577634142178637741950361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P08LogY ^ 2) = (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogY) := pow_two q11EdgeS004G011082P08LogY
  have hBridge8 : (q11EdgeS004G011082P08LogY ^ 2) = N3.frac (24500839771921011312025) (1577634142178637741950361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P08LogH2 = N3.frac (101914908299576430305421077301435524075189130072136421505736164011104623904) (503916250720496965300455586492611541296800373821198222805818922071594971395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P08LogH3 = N3.frac (9237709123537593150117553540326066499406607924077) (63882523488571638248687053084824292667139492778239) := rfl
  have hInt19 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (63882523488571638248687053084824292667139492778239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100783250144099393060091117298522308259360074764239644561163784414318994279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24500839771921011312025 : Int) * (9237709123537593150117553540326066499406607924077 : Int) * (100783250144099393060091117298522308259360074764239644561163784414318994279 : Int) = (226331631095407449065992000582643163165811061579355388914475919357125925 : Int) * 1577634142178637741950361 * 63882523488571638248687053084824292667139492778239 := rfl
  have hBridge23 : ((q11EdgeS004G011082P08LogY ^ 2) * q11EdgeS004G011082P08LogH3) = N3.frac (226331631095407449065992000582643163165811061579355388914475919357125925) (100783250144099393060091117298522308259360074764239644561163784414318994279) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100783250144099393060091117298522308259360074764239644561163784414318994279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (503916250720496965300455586492611541296800373821198222805818922071594971395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 100783250144099393060091117298522308259360074764239644561163784414318994279 + (226331631095407449065992000582643163165811061579355388914475919357125925 : Int) * 5) * (503916250720496965300455586492611541296800373821198222805818922071594971395 : Int) = (101914908299576430305421077301435524075189130072136421505736164011104623904 : Int) * 5 * 100783250144099393060091117298522308259360074764239644561163784414318994279 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G011082P08LogY ^ 2) * q11EdgeS004G011082P08LogH3)) = N3.frac (101914908299576430305421077301435524075189130072136421505736164011104623904) (503916250720496965300455586492611541296800373821198222805818922071594971395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (503916250720496965300455586492611541296800373821198222805818922071594971395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (503916250720496965300455586492611541296800373821198222805818922071594971395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101914908299576430305421077301435524075189130072136421505736164011104623904 : Int) * 503916250720496965300455586492611541296800373821198222805818922071594971395 = (101914908299576430305421077301435524075189130072136421505736164011104623904 : Int) * 503916250720496965300455586492611541296800373821198222805818922071594971395 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G011082P08LogY ^ 2) * q11EdgeS004G011082P08LogH3)) = q11EdgeS004G011082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P08LogY ^ 2) 2 3 q11EdgeS004G011082P08LogH3 q11EdgeS004G011082P08LogH2 q11EdgeS004G011082P08LogH3_exact hBridge32
theorem q11EdgeS004G011082P08LogH1_exact : hsum (q11EdgeS004G011082P08LogY ^ 2) 1 5 = q11EdgeS004G011082P08LogH1 := by
  have hBridge1 : q11EdgeS004G011082P08LogY = N3.frac (156527440955) (1256039068731) := rfl
  have hInt2 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156527440955 : Int) * (156527440955 : Int) * (1577634142178637741950361 : Int) = (24500839771921011312025 : Int) * 1256039068731 * 1256039068731 := rfl
  have hBridge6 : (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogY) = N3.frac (24500839771921011312025) (1577634142178637741950361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P08LogY ^ 2) = (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogY) := pow_two q11EdgeS004G011082P08LogY
  have hBridge8 : (q11EdgeS004G011082P08LogY ^ 2) = N3.frac (24500839771921011312025) (1577634142178637741950361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P08LogH1 = N3.frac (53499098963410693848977139080494473534629270226251128173675680494068376401503763084852772597190693) (158999096387061314565237914726997797394970347132235749190785171246023906677230202129169097460984719) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P08LogH2 = N3.frac (101914908299576430305421077301435524075189130072136421505736164011104623904) (503916250720496965300455586492611541296800373821198222805818922071594971395) := rfl
  have hInt19 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (503916250720496965300455586492611541296800373821198222805818922071594971395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (158999096387061314565237914726997797394970347132235749190785171246023906677230202129169097460984719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24500839771921011312025 : Int) * (101914908299576430305421077301435524075189130072136421505736164011104623904 : Int) * (158999096387061314565237914726997797394970347132235749190785171246023906677230202129169097460984719 : Int) = (499400167723588993897834171495207736305821182172545110080623412060407509093695708463073443529120 : Int) * 1577634142178637741950361 * 503916250720496965300455586492611541296800373821198222805818922071594971395 := rfl
  have hBridge23 : ((q11EdgeS004G011082P08LogY ^ 2) * q11EdgeS004G011082P08LogH2) = N3.frac (499400167723588993897834171495207736305821182172545110080623412060407509093695708463073443529120) (158999096387061314565237914726997797394970347132235749190785171246023906677230202129169097460984719) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (158999096387061314565237914726997797394970347132235749190785171246023906677230202129169097460984719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (158999096387061314565237914726997797394970347132235749190785171246023906677230202129169097460984719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 158999096387061314565237914726997797394970347132235749190785171246023906677230202129169097460984719 + (499400167723588993897834171495207736305821182172545110080623412060407509093695708463073443529120 : Int) * 3) * (158999096387061314565237914726997797394970347132235749190785171246023906677230202129169097460984719 : Int) = (53499098963410693848977139080494473534629270226251128173675680494068376401503763084852772597190693 : Int) * 3 * 158999096387061314565237914726997797394970347132235749190785171246023906677230202129169097460984719 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G011082P08LogY ^ 2) * q11EdgeS004G011082P08LogH2)) = N3.frac (53499098963410693848977139080494473534629270226251128173675680494068376401503763084852772597190693) (158999096387061314565237914726997797394970347132235749190785171246023906677230202129169097460984719) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (158999096387061314565237914726997797394970347132235749190785171246023906677230202129169097460984719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (158999096387061314565237914726997797394970347132235749190785171246023906677230202129169097460984719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53499098963410693848977139080494473534629270226251128173675680494068376401503763084852772597190693 : Int) * 158999096387061314565237914726997797394970347132235749190785171246023906677230202129169097460984719 = (53499098963410693848977139080494473534629270226251128173675680494068376401503763084852772597190693 : Int) * 158999096387061314565237914726997797394970347132235749190785171246023906677230202129169097460984719 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G011082P08LogY ^ 2) * q11EdgeS004G011082P08LogH2)) = q11EdgeS004G011082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P08LogY ^ 2) 1 4 q11EdgeS004G011082P08LogH2 q11EdgeS004G011082P08LogH1 q11EdgeS004G011082P08LogH2_exact hBridge32
theorem q11EdgeS004G011082P08LogH0_exact : hsum (q11EdgeS004G011082P08LogY ^ 2) 0 6 = q11EdgeS004G011082P08LogH0 := by
  have hBridge1 : q11EdgeS004G011082P08LogY = N3.frac (156527440955) (1256039068731) := rfl
  have hInt2 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156527440955 : Int) * (156527440955 : Int) * (1577634142178637741950361 : Int) = (24500839771921011312025 : Int) * 1256039068731 * 1256039068731 := rfl
  have hBridge6 : (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogY) = N3.frac (24500839771921011312025) (1577634142178637741950361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P08LogY ^ 2) = (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogY) := pow_two q11EdgeS004G011082P08LogY
  have hBridge8 : (q11EdgeS004G011082P08LogY ^ 2) = N3.frac (24500839771921011312025) (1577634142178637741950361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P08LogH0 = N3.frac (252153175887424687333243826087588749914611175716740378372935654058928069653301830802271140652332959245213665339787726516884) (250842403035780016456253655730124810515019466829884448020101394530867136766611792923896007664782335537794516469798677533559) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P08LogH1 = N3.frac (53499098963410693848977139080494473534629270226251128173675680494068376401503763084852772597190693) (158999096387061314565237914726997797394970347132235749190785171246023906677230202129169097460984719) := rfl
  have hInt19 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (158999096387061314565237914726997797394970347132235749190785171246023906677230202129169097460984719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (250842403035780016456253655730124810515019466829884448020101394530867136766611792923896007664782335537794516469798677533559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24500839771921011312025 : Int) * (53499098963410693848977139080494473534629270226251128173675680494068376401503763084852772597190693 : Int) * (250842403035780016456253655730124810515019466829884448020101394530867136766611792923896007664782335537794516469798677533559 : Int) = (1310772851644670876990170357463939399591708886855930352834259528060932886690037878375132987550623707419148869989048983325 : Int) * 1577634142178637741950361 * 158999096387061314565237914726997797394970347132235749190785171246023906677230202129169097460984719 := rfl
  have hBridge23 : ((q11EdgeS004G011082P08LogY ^ 2) * q11EdgeS004G011082P08LogH1) = N3.frac (1310772851644670876990170357463939399591708886855930352834259528060932886690037878375132987550623707419148869989048983325) (250842403035780016456253655730124810515019466829884448020101394530867136766611792923896007664782335537794516469798677533559) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (250842403035780016456253655730124810515019466829884448020101394530867136766611792923896007664782335537794516469798677533559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (250842403035780016456253655730124810515019466829884448020101394530867136766611792923896007664782335537794516469798677533559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 250842403035780016456253655730124810515019466829884448020101394530867136766611792923896007664782335537794516469798677533559 + (1310772851644670876990170357463939399591708886855930352834259528060932886690037878375132987550623707419148869989048983325 : Int) * 1) * (250842403035780016456253655730124810515019466829884448020101394530867136766611792923896007664782335537794516469798677533559 : Int) = (252153175887424687333243826087588749914611175716740378372935654058928069653301830802271140652332959245213665339787726516884 : Int) * 1 * 250842403035780016456253655730124810515019466829884448020101394530867136766611792923896007664782335537794516469798677533559 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G011082P08LogY ^ 2) * q11EdgeS004G011082P08LogH1)) = N3.frac (252153175887424687333243826087588749914611175716740378372935654058928069653301830802271140652332959245213665339787726516884) (250842403035780016456253655730124810515019466829884448020101394530867136766611792923896007664782335537794516469798677533559) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (250842403035780016456253655730124810515019466829884448020101394530867136766611792923896007664782335537794516469798677533559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (250842403035780016456253655730124810515019466829884448020101394530867136766611792923896007664782335537794516469798677533559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (252153175887424687333243826087588749914611175716740378372935654058928069653301830802271140652332959245213665339787726516884 : Int) * 250842403035780016456253655730124810515019466829884448020101394530867136766611792923896007664782335537794516469798677533559 = (252153175887424687333243826087588749914611175716740378372935654058928069653301830802271140652332959245213665339787726516884 : Int) * 250842403035780016456253655730124810515019466829884448020101394530867136766611792923896007664782335537794516469798677533559 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G011082P08LogY ^ 2) * q11EdgeS004G011082P08LogH1)) = q11EdgeS004G011082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P08LogY ^ 2) 0 5 q11EdgeS004G011082P08LogH1 q11EdgeS004G011082P08LogH0 q11EdgeS004G011082P08LogH1_exact hBridge32
theorem q11EdgeS004G011082P08LogP0_exact : (q11EdgeS004G011082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G011082P08LogP0 := by
  have hBridge1 : q11EdgeS004G011082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G011082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G011082P08LogP1_exact : (q11EdgeS004G011082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G011082P08LogP1 := by
  have hBridge1 : q11EdgeS004G011082P08LogP1 = N3.frac (24500839771921011312025) (1577634142178637741950361) := rfl
  have hBridge2 : q11EdgeS004G011082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G011082P08LogY = N3.frac (156527440955) (1256039068731) := rfl
  have hInt4 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (156527440955 : Int) * (156527440955 : Int) * (1577634142178637741950361 : Int) = (24500839771921011312025 : Int) * 1256039068731 * 1256039068731 := rfl
  have hBridge8 : (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogY) = N3.frac (24500839771921011312025) (1577634142178637741950361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P08LogY ^ 2) = (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogY) := pow_two q11EdgeS004G011082P08LogY
  have hBridge10 : (q11EdgeS004G011082P08LogY ^ 2) = N3.frac (24500839771921011312025) (1577634142178637741950361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (24500839771921011312025 : Int) * (1577634142178637741950361 : Int) = (24500839771921011312025 : Int) * 1 * 1577634142178637741950361 := rfl
  have hBridge15 : (q11EdgeS004G011082P08LogP0 * (q11EdgeS004G011082P08LogY ^ 2)) = N3.frac (24500839771921011312025) (1577634142178637741950361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24500839771921011312025 : Int) * 1577634142178637741950361 = (24500839771921011312025 : Int) * 1577634142178637741950361 := rfl
  have hBridge19 : (q11EdgeS004G011082P08LogP0 * (q11EdgeS004G011082P08LogY ^ 2)) = q11EdgeS004G011082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P08LogY ^ 2) 0 q11EdgeS004G011082P08LogP0 q11EdgeS004G011082P08LogP1 q11EdgeS004G011082P08LogP0_exact hBridge19
theorem q11EdgeS004G011082P08LogP2_exact : (q11EdgeS004G011082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G011082P08LogP2 := by
  have hBridge1 : q11EdgeS004G011082P08LogP2 = N3.frac (600291149529346433608254282929428011909600625) (2488929486567726165533261808499647766252188030321) := rfl
  have hBridge2 : q11EdgeS004G011082P08LogP1 = N3.frac (24500839771921011312025) (1577634142178637741950361) := rfl
  have hBridge3 : q11EdgeS004G011082P08LogY = N3.frac (156527440955) (1256039068731) := rfl
  have hInt4 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (156527440955 : Int) * (156527440955 : Int) * (1577634142178637741950361 : Int) = (24500839771921011312025 : Int) * 1256039068731 * 1256039068731 := rfl
  have hBridge8 : (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogY) = N3.frac (24500839771921011312025) (1577634142178637741950361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P08LogY ^ 2) = (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogY) := pow_two q11EdgeS004G011082P08LogY
  have hBridge10 : (q11EdgeS004G011082P08LogY ^ 2) = N3.frac (24500839771921011312025) (1577634142178637741950361) := hBridge9.trans hBridge8
  have hInt11 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2488929486567726165533261808499647766252188030321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24500839771921011312025 : Int) * (24500839771921011312025 : Int) * (2488929486567726165533261808499647766252188030321 : Int) = (600291149529346433608254282929428011909600625 : Int) * 1577634142178637741950361 * 1577634142178637741950361 := rfl
  have hBridge15 : (q11EdgeS004G011082P08LogP1 * (q11EdgeS004G011082P08LogY ^ 2)) = N3.frac (600291149529346433608254282929428011909600625) (2488929486567726165533261808499647766252188030321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2488929486567726165533261808499647766252188030321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2488929486567726165533261808499647766252188030321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (600291149529346433608254282929428011909600625 : Int) * 2488929486567726165533261808499647766252188030321 = (600291149529346433608254282929428011909600625 : Int) * 2488929486567726165533261808499647766252188030321 := rfl
  have hBridge19 : (q11EdgeS004G011082P08LogP1 * (q11EdgeS004G011082P08LogY ^ 2)) = q11EdgeS004G011082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P08LogY ^ 2) 1 q11EdgeS004G011082P08LogP1 q11EdgeS004G011082P08LogP2 q11EdgeS004G011082P08LogP1_exact hBridge19
theorem q11EdgeS004G011082P08LogP3_exact : (q11EdgeS004G011082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G011082P08LogP3 := by
  have hBridge1 : q11EdgeS004G011082P08LogP3 = N3.frac (14707637271120793971411146389136709052466862703458105472325010015625) (3926620135484391937406147427215154867247795120684661476408978613544895881) := rfl
  have hBridge2 : q11EdgeS004G011082P08LogP2 = N3.frac (600291149529346433608254282929428011909600625) (2488929486567726165533261808499647766252188030321) := rfl
  have hBridge3 : q11EdgeS004G011082P08LogY = N3.frac (156527440955) (1256039068731) := rfl
  have hInt4 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (156527440955 : Int) * (156527440955 : Int) * (1577634142178637741950361 : Int) = (24500839771921011312025 : Int) * 1256039068731 * 1256039068731 := rfl
  have hBridge8 : (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogY) = N3.frac (24500839771921011312025) (1577634142178637741950361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P08LogY ^ 2) = (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogY) := pow_two q11EdgeS004G011082P08LogY
  have hBridge10 : (q11EdgeS004G011082P08LogY ^ 2) = N3.frac (24500839771921011312025) (1577634142178637741950361) := hBridge9.trans hBridge8
  have hInt11 : (2488929486567726165533261808499647766252188030321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3926620135484391937406147427215154867247795120684661476408978613544895881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (600291149529346433608254282929428011909600625 : Int) * (24500839771921011312025 : Int) * (3926620135484391937406147427215154867247795120684661476408978613544895881 : Int) = (14707637271120793971411146389136709052466862703458105472325010015625 : Int) * 2488929486567726165533261808499647766252188030321 * 1577634142178637741950361 := rfl
  have hBridge15 : (q11EdgeS004G011082P08LogP2 * (q11EdgeS004G011082P08LogY ^ 2)) = N3.frac (14707637271120793971411146389136709052466862703458105472325010015625) (3926620135484391937406147427215154867247795120684661476408978613544895881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3926620135484391937406147427215154867247795120684661476408978613544895881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3926620135484391937406147427215154867247795120684661476408978613544895881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14707637271120793971411146389136709052466862703458105472325010015625 : Int) * 3926620135484391937406147427215154867247795120684661476408978613544895881 = (14707637271120793971411146389136709052466862703458105472325010015625 : Int) * 3926620135484391937406147427215154867247795120684661476408978613544895881 := rfl
  have hBridge19 : (q11EdgeS004G011082P08LogP2 * (q11EdgeS004G011082P08LogY ^ 2)) = q11EdgeS004G011082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P08LogY ^ 2) 2 q11EdgeS004G011082P08LogP2 q11EdgeS004G011082P08LogP3 q11EdgeS004G011082P08LogP2_exact hBridge19
theorem q11EdgeS004G011082P08LogP4_exact : (q11EdgeS004G011082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G011082P08LogP4 := by
  have hBridge1 : q11EdgeS004G011082P08LogP4 = N3.frac (360349464203264158979710005541532813785303976995986129570000833454485221223587047000390625) (6194769989106284983061217456896018080323520018139055163277344334260671688723254628409185615363041) := rfl
  have hBridge2 : q11EdgeS004G011082P08LogP3 = N3.frac (14707637271120793971411146389136709052466862703458105472325010015625) (3926620135484391937406147427215154867247795120684661476408978613544895881) := rfl
  have hBridge3 : q11EdgeS004G011082P08LogY = N3.frac (156527440955) (1256039068731) := rfl
  have hInt4 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (156527440955 : Int) * (156527440955 : Int) * (1577634142178637741950361 : Int) = (24500839771921011312025 : Int) * 1256039068731 * 1256039068731 := rfl
  have hBridge8 : (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogY) = N3.frac (24500839771921011312025) (1577634142178637741950361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P08LogY ^ 2) = (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogY) := pow_two q11EdgeS004G011082P08LogY
  have hBridge10 : (q11EdgeS004G011082P08LogY ^ 2) = N3.frac (24500839771921011312025) (1577634142178637741950361) := hBridge9.trans hBridge8
  have hInt11 : (3926620135484391937406147427215154867247795120684661476408978613544895881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6194769989106284983061217456896018080323520018139055163277344334260671688723254628409185615363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14707637271120793971411146389136709052466862703458105472325010015625 : Int) * (24500839771921011312025 : Int) * (6194769989106284983061217456896018080323520018139055163277344334260671688723254628409185615363041 : Int) = (360349464203264158979710005541532813785303976995986129570000833454485221223587047000390625 : Int) * 3926620135484391937406147427215154867247795120684661476408978613544895881 * 1577634142178637741950361 := rfl
  have hBridge15 : (q11EdgeS004G011082P08LogP3 * (q11EdgeS004G011082P08LogY ^ 2)) = N3.frac (360349464203264158979710005541532813785303976995986129570000833454485221223587047000390625) (6194769989106284983061217456896018080323520018139055163277344334260671688723254628409185615363041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6194769989106284983061217456896018080323520018139055163277344334260671688723254628409185615363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6194769989106284983061217456896018080323520018139055163277344334260671688723254628409185615363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (360349464203264158979710005541532813785303976995986129570000833454485221223587047000390625 : Int) * 6194769989106284983061217456896018080323520018139055163277344334260671688723254628409185615363041 = (360349464203264158979710005541532813785303976995986129570000833454485221223587047000390625 : Int) * 6194769989106284983061217456896018080323520018139055163277344334260671688723254628409185615363041 := rfl
  have hBridge19 : (q11EdgeS004G011082P08LogP3 * (q11EdgeS004G011082P08LogY ^ 2)) = q11EdgeS004G011082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P08LogY ^ 2) 3 q11EdgeS004G011082P08LogP3 q11EdgeS004G011082P08LogP4 q11EdgeS004G011082P08LogP3_exact hBridge19
theorem q11EdgeS004G011082P08LogP5_exact : (q11EdgeS004G011082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G011082P08LogP5 := by
  have hBridge1 : q11EdgeS004G011082P08LogP5 = N3.frac (8828864484341761267162299780168178453850339892361718893249559152158766943186853751147725159570171985218759765625) (9773080637757662978815077495978888721364394811553939533250703683020797536361498425606337960965545540433552589732416007801) := rfl
  have hBridge2 : q11EdgeS004G011082P08LogP4 = N3.frac (360349464203264158979710005541532813785303976995986129570000833454485221223587047000390625) (6194769989106284983061217456896018080323520018139055163277344334260671688723254628409185615363041) := rfl
  have hBridge3 : q11EdgeS004G011082P08LogY = N3.frac (156527440955) (1256039068731) := rfl
  have hInt4 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (156527440955 : Int) * (156527440955 : Int) * (1577634142178637741950361 : Int) = (24500839771921011312025 : Int) * 1256039068731 * 1256039068731 := rfl
  have hBridge8 : (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogY) = N3.frac (24500839771921011312025) (1577634142178637741950361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P08LogY ^ 2) = (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogY) := pow_two q11EdgeS004G011082P08LogY
  have hBridge10 : (q11EdgeS004G011082P08LogY ^ 2) = N3.frac (24500839771921011312025) (1577634142178637741950361) := hBridge9.trans hBridge8
  have hInt11 : (6194769989106284983061217456896018080323520018139055163277344334260671688723254628409185615363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9773080637757662978815077495978888721364394811553939533250703683020797536361498425606337960965545540433552589732416007801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (360349464203264158979710005541532813785303976995986129570000833454485221223587047000390625 : Int) * (24500839771921011312025 : Int) * (9773080637757662978815077495978888721364394811553939533250703683020797536361498425606337960965545540433552589732416007801 : Int) = (8828864484341761267162299780168178453850339892361718893249559152158766943186853751147725159570171985218759765625 : Int) * 6194769989106284983061217456896018080323520018139055163277344334260671688723254628409185615363041 * 1577634142178637741950361 := rfl
  have hBridge15 : (q11EdgeS004G011082P08LogP4 * (q11EdgeS004G011082P08LogY ^ 2)) = N3.frac (8828864484341761267162299780168178453850339892361718893249559152158766943186853751147725159570171985218759765625) (9773080637757662978815077495978888721364394811553939533250703683020797536361498425606337960965545540433552589732416007801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9773080637757662978815077495978888721364394811553939533250703683020797536361498425606337960965545540433552589732416007801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9773080637757662978815077495978888721364394811553939533250703683020797536361498425606337960965545540433552589732416007801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8828864484341761267162299780168178453850339892361718893249559152158766943186853751147725159570171985218759765625 : Int) * 9773080637757662978815077495978888721364394811553939533250703683020797536361498425606337960965545540433552589732416007801 = (8828864484341761267162299780168178453850339892361718893249559152158766943186853751147725159570171985218759765625 : Int) * 9773080637757662978815077495978888721364394811553939533250703683020797536361498425606337960965545540433552589732416007801 := rfl
  have hBridge19 : (q11EdgeS004G011082P08LogP4 * (q11EdgeS004G011082P08LogY ^ 2)) = q11EdgeS004G011082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P08LogY ^ 2) 4 q11EdgeS004G011082P08LogP4 q11EdgeS004G011082P08LogP5 q11EdgeS004G011082P08LogP4_exact hBridge19
theorem q11EdgeS004G011082P08LogP6_exact : (q11EdgeS004G011082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G011082P08LogP6 := by
  have hBridge1 : q11EdgeS004G011082P08LogP6 = N3.frac (216314594098861515273091961378937539999870758829578898834907166297184565018435156423931444293850550239567639986080867510256562744140625) (15418345688391464494535911869987029204874475206906057673352558451232469510788273701329117424389330704130910233011228958640666004578497627130766161) := rfl
  have hBridge2 : q11EdgeS004G011082P08LogP5 = N3.frac (8828864484341761267162299780168178453850339892361718893249559152158766943186853751147725159570171985218759765625) (9773080637757662978815077495978888721364394811553939533250703683020797536361498425606337960965545540433552589732416007801) := rfl
  have hBridge3 : q11EdgeS004G011082P08LogY = N3.frac (156527440955) (1256039068731) := rfl
  have hInt4 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (156527440955 : Int) * (156527440955 : Int) * (1577634142178637741950361 : Int) = (24500839771921011312025 : Int) * 1256039068731 * 1256039068731 := rfl
  have hBridge8 : (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogY) = N3.frac (24500839771921011312025) (1577634142178637741950361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P08LogY ^ 2) = (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogY) := pow_two q11EdgeS004G011082P08LogY
  have hBridge10 : (q11EdgeS004G011082P08LogY ^ 2) = N3.frac (24500839771921011312025) (1577634142178637741950361) := hBridge9.trans hBridge8
  have hInt11 : (9773080637757662978815077495978888721364394811553939533250703683020797536361498425606337960965545540433552589732416007801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15418345688391464494535911869987029204874475206906057673352558451232469510788273701329117424389330704130910233011228958640666004578497627130766161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8828864484341761267162299780168178453850339892361718893249559152158766943186853751147725159570171985218759765625 : Int) * (24500839771921011312025 : Int) * (15418345688391464494535911869987029204874475206906057673352558451232469510788273701329117424389330704130910233011228958640666004578497627130766161 : Int) = (216314594098861515273091961378937539999870758829578898834907166297184565018435156423931444293850550239567639986080867510256562744140625 : Int) * 9773080637757662978815077495978888721364394811553939533250703683020797536361498425606337960965545540433552589732416007801 * 1577634142178637741950361 := rfl
  have hBridge15 : (q11EdgeS004G011082P08LogP5 * (q11EdgeS004G011082P08LogY ^ 2)) = N3.frac (216314594098861515273091961378937539999870758829578898834907166297184565018435156423931444293850550239567639986080867510256562744140625) (15418345688391464494535911869987029204874475206906057673352558451232469510788273701329117424389330704130910233011228958640666004578497627130766161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15418345688391464494535911869987029204874475206906057673352558451232469510788273701329117424389330704130910233011228958640666004578497627130766161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15418345688391464494535911869987029204874475206906057673352558451232469510788273701329117424389330704130910233011228958640666004578497627130766161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (216314594098861515273091961378937539999870758829578898834907166297184565018435156423931444293850550239567639986080867510256562744140625 : Int) * 15418345688391464494535911869987029204874475206906057673352558451232469510788273701329117424389330704130910233011228958640666004578497627130766161 = (216314594098861515273091961378937539999870758829578898834907166297184565018435156423931444293850550239567639986080867510256562744140625 : Int) * 15418345688391464494535911869987029204874475206906057673352558451232469510788273701329117424389330704130910233011228958640666004578497627130766161 := rfl
  have hBridge19 : (q11EdgeS004G011082P08LogP5 * (q11EdgeS004G011082P08LogY ^ 2)) = q11EdgeS004G011082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P08LogY ^ 2) 5 q11EdgeS004G011082P08LogP5 q11EdgeS004G011082P08LogP6 q11EdgeS004G011082P08LogP5_exact hBridge19
def q11EdgeS004G011082P08LogPositive : QI := ⟨((137737010711 : Rat) / 549755813888), ((34434252679 : Rat) / 137438953472)⟩
theorem q11EdgeS004G011082P08LogPositive_exact : logPos q11EdgeS004G011082P08LogArgument q11EdgeS004G011082P08LogK = q11EdgeS004G011082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G011082P08LogArgument q11EdgeS004G011082P08LogK q11EdgeS004G011082P08LogDown q11EdgeS004G011082P08LogUp q11EdgeS004G011082P08LogY q11EdgeS004G011082P08LogH0 q11EdgeS004G011082P08LogP6 q11EdgeS004G011082P08LogPositive
    q11EdgeS004G011082P08LogDown_exact q11EdgeS004G011082P08LogUp_exact q11EdgeS004G011082P08LogY_exact q11EdgeS004G011082P08LogH0_exact q11EdgeS004G011082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P08LogDown = N3.frac (706283254843) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G011082P08LogUp = N3.frac (1412566509687) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G011082P08LogY = N3.frac (156527440955) (1256039068731) := rfl
  have hBridge7 : q11EdgeS004G011082P08LogH0 = N3.frac (252153175887424687333243826087588749914611175716740378372935654058928069653301830802271140652332959245213665339787726516884) (250842403035780016456253655730124810515019466829884448020101394530867136766611792923896007664782335537794516469798677533559) := rfl
  have hBridge8 : q11EdgeS004G011082P08LogP6 = N3.frac (216314594098861515273091961378937539999870758829578898834907166297184565018435156423931444293850550239567639986080867510256562744140625) (15418345688391464494535911869987029204874475206906057673352558451232469510788273701329117424389330704130910233011228958640666004578497627130766161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (706283254843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 706283254842 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G011082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1256039068731 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1256039068730 rfl
  have hInt15 : (0 : Int) * 1256039068731 ≤ (156527440955 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 156527440955 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G011082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (250842403035780016456253655730124810515019466829884448020101394530867136766611792923896007664782335537794516469798677533559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (315067858307307299141892696544380248861682887605344206891508132354744775098227486878332557023562042754710590520364372616306818360043629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (156527440955 : Int) * (252153175887424687333243826087588749914611175716740378372935654058928069653301830802271140652332959245213665339787726516884 : Int) * (315067858307307299141892696544380248861682887605344206891508132354744775098227486878332557023562042754710590520364372616306818360043629 : Int) = (39468891350334597473563659396543336710581562098785209380834044560723169513249329641695896248358547461255603367832753374605248120584220 : Int) * 1256039068731 * 250842403035780016456253655730124810515019466829884448020101394530867136766611792923896007664782335537794516469798677533559 := rfl
  have hBridge21 : (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogH0) = N3.frac (39468891350334597473563659396543336710581562098785209380834044560723169513249329641695896248358547461255603367832753374605248120584220) (315067858307307299141892696544380248861682887605344206891508132354744775098227486878332557023562042754710590520364372616306818360043629) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (315067858307307299141892696544380248861682887605344206891508132354744775098227486878332557023562042754710590520364372616306818360043629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (315067858307307299141892696544380248861682887605344206891508132354744775098227486878332557023562042754710590520364372616306818360043629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (39468891350334597473563659396543336710581562098785209380834044560723169513249329641695896248358547461255603367832753374605248120584220 : Int) * (315067858307307299141892696544380248861682887605344206891508132354744775098227486878332557023562042754710590520364372616306818360043629 : Int) = (78937782700669194947127318793086673421163124197570418761668089121446339026498659283391792496717094922511206735665506749210496241168440 : Int) * 1 * 315067858307307299141892696544380248861682887605344206891508132354744775098227486878332557023562042754710590520364372616306818360043629 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogH0)) = N3.frac (78937782700669194947127318793086673421163124197570418761668089121446339026498659283391792496717094922511206735665506749210496241168440) (315067858307307299141892696544380248861682887605344206891508132354744775098227486878332557023562042754710590520364372616306818360043629) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15418345688391464494535911869987029204874475206906057673352558451232469510788273701329117424389330704130910233011228958640666004578497627130766161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (19366044559819844181086138383214396911539835244634633219840324111722274683519854457532563086664120243988972983782782235076841044056386741768420808420968011691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (156527440955 : Int) * (216314594098861515273091961378937539999870758829578898834907166297184565018435156423931444293850550239567639986080867510256562744140625 : Int) * (19366044559819844181086138383214396911539835244634633219840324111722274683519854457532563086664120243988972983782782235076841044056386741768420808420968011691 : Int) = (33859169855514337264630732685026786172962720910327955994894849765488922983660467433643118095673563672218184872649970011066861981834724451904296875 : Int) * 1256039068731 * 15418345688391464494535911869987029204874475206906057673352558451232469510788273701329117424389330704130910233011228958640666004578497627130766161 := rfl
  have hBridge31 : (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogP6) = N3.frac (33859169855514337264630732685026786172962720910327955994894849765488922983660467433643118095673563672218184872649970011066861981834724451904296875) (19366044559819844181086138383214396911539835244634633219840324111722274683519854457532563086664120243988972983782782235076841044056386741768420808420968011691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1256039068731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (156527440955 : Int) * (156527440955 : Int) * (1577634142178637741950361 : Int) = (24500839771921011312025 : Int) * 1256039068731 * 1256039068731 := rfl
  have hBridge36 : (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogY) = N3.frac (24500839771921011312025) (1577634142178637741950361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G011082P08LogY ^ 2) = (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogY) := pow_two q11EdgeS004G011082P08LogY
  have hBridge38 : (q11EdgeS004G011082P08LogY ^ 2) = N3.frac (24500839771921011312025) (1577634142178637741950361) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1577634142178637741950361 - (24500839771921011312025 : Int) * 1) * (1577634142178637741950361 : Int) = (1553133302406716730638336 : Int) * 1 * 1577634142178637741950361 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G011082P08LogY ^ 2)) = N3.frac (1553133302406716730638336) (1577634142178637741950361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (19366044559819844181086138383214396911539835244634633219840324111722274683519854457532563086664120243988972983782782235076841044056386741768420808420968011691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1577634142178637741950361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19065287659287260474217665708814272770619966319675838354954033069783653503594188095967838554304558718491603127692415579795020391976439702779351739567142076416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1553133302406716730638336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (33859169855514337264630732685026786172962720910327955994894849765488922983660467433643118095673563672218184872649970011066861981834724451904296875 : Int) * 1577634142178637741950361 * (19065287659287260474217665708814272770619966319675838354954033069783653503594188095967838554304558718491603127692415579795020391976439702779351739567142076416 : Int) = (33859169855514337264630732685026786172962720910327955994894849765488922983660467433643118095673563672218184872649970011066861981834724451904296875 : Int) * 19366044559819844181086138383214396911539835244634633219840324111722274683519854457532563086664120243988972983782782235076841044056386741768420808420968011691 * (1553133302406716730638336 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogP6) / ((1 : Rat) - (q11EdgeS004G011082P08LogY ^ 2))) = N3.frac (33859169855514337264630732685026786172962720910327955994894849765488922983660467433643118095673563672218184872649970011066861981834724451904296875) (19065287659287260474217665708814272770619966319675838354954033069783653503594188095967838554304558718491603127692415579795020391976439702779351739567142076416) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (19065287659287260474217665708814272770619966319675838354954033069783653503594188095967838554304558718491603127692415579795020391976439702779351739567142076416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (9532643829643630237108832854407136385309983159837919177477016534891826751797094047983919277152279359245801563846207789897510195988219851389675869783571038208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (33859169855514337264630732685026786172962720910327955994894849765488922983660467433643118095673563672218184872649970011066861981834724451904296875 : Int) * (9532643829643630237108832854407136385309983159837919177477016534891826751797094047983919277152279359245801563846207789897510195988219851389675869783571038208 : Int) = (33859169855514337264630732685026786172962720910327955994894849765488922983660467433643118095673563672218184872649970011066861981834724451904296875 : Int) * 1 * 19065287659287260474217665708814272770619966319675838354954033069783653503594188095967838554304558718491603127692415579795020391976439702779351739567142076416 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogP6) / ((1 : Rat) - (q11EdgeS004G011082P08LogY ^ 2)))) = N3.frac (33859169855514337264630732685026786172962720910327955994894849765488922983660467433643118095673563672218184872649970011066861981834724451904296875) (9532643829643630237108832854407136385309983159837919177477016534891826751797094047983919277152279359245801563846207789897510195988219851389675869783571038208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G011082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G011082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G011082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G011082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1412566509687 : Int) * 549755813888 - (706283254843 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G011082P08LogUp - q11EdgeS004G011082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1412566509686 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (706283254843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1412566509686 : Int) = (1 : Int) * 1099511627776 * (706283254843 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G011082P08LogUp - q11EdgeS004G011082P08LogDown) / q11EdgeS004G011082P08LogDown) = N3.frac (1) (1412566509686) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (315067858307307299141892696544380248861682887605344206891508132354744775098227486878332557023562042754710590520364372616306818360043629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (9532643829643630237108832854407136385309983159837919177477016534891826751797094047983919277152279359245801563846207789897510195988219851389675869783571038208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (734013574882559528257380129789349501668868703307519776665730273186670659888376241694761784340725510661926720416157999822108285091092928557005041973334969942016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((78937782700669194947127318793086673421163124197570418761668089121446339026498659283391792496717094922511206735665506749210496241168440 : Int) * 9532643829643630237108832854407136385309983159837919177477016534891826751797094047983919277152279359245801563846207789897510195988219851389675869783571038208 - (33859169855514337264630732685026786172962720910327955994894849765488922983660467433643118095673563672218184872649970011066861981834724451904296875 : Int) * 315067858307307299141892696544380248861682887605344206891508132354744775098227486878332557023562042754710590520364372616306818360043629) * (734013574882559528257380129789349501668868703307519776665730273186670659888376241694761784340725510661926720416157999822108285091092928557005041973334969942016 : Int) = (183901348693224055813779106465857249205904850997400567945940160883111351965320429042473749150713500590043776327044061606672772601779043004206072154108915114385 : Int) * 315067858307307299141892696544380248861682887605344206891508132354744775098227486878332557023562042754710590520364372616306818360043629 * 9532643829643630237108832854407136385309983159837919177477016534891826751797094047983919277152279359245801563846207789897510195988219851389675869783571038208 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogP6) / ((1 : Rat) - (q11EdgeS004G011082P08LogY ^ 2))))) = N3.frac (183901348693224055813779106465857249205904850997400567945940160883111351965320429042473749150713500590043776327044061606672772601779043004206072154108915114385) (734013574882559528257380129789349501668868703307519776665730273186670659888376241694761784340725510661926720416157999822108285091092928557005041973334969942016) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G011082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (734013574882559528257380129789349501668868703307519776665730273186670659888376241694761784340725510661926720416157999822108285091092928557005041973334969942016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (734013574882559528257380129789349501668868703307519776665730273186670659888376241694761784340725510661926720416157999822108285091092928557005041973334969942016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((183901348693224055813779106465857249205904850997400567945940160883111351965320429042473749150713500590043776327044061606672772601779043004206072154108915114385 : Int) * 1 + (0 : Int) * 734013574882559528257380129789349501668868703307519776665730273186670659888376241694761784340725510661926720416157999822108285091092928557005041973334969942016) * (734013574882559528257380129789349501668868703307519776665730273186670659888376241694761784340725510661926720416157999822108285091092928557005041973334969942016 : Int) = (183901348693224055813779106465857249205904850997400567945940160883111351965320429042473749150713500590043776327044061606672772601779043004206072154108915114385 : Int) * 734013574882559528257380129789349501668868703307519776665730273186670659888376241694761784340725510661926720416157999822108285091092928557005041973334969942016 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogP6) / ((1 : Rat) - (q11EdgeS004G011082P08LogY ^ 2))))) + ((q11EdgeS004G011082P08LogK : Rat) * L2.lo)) = N3.frac (183901348693224055813779106465857249205904850997400567945940160883111351965320429042473749150713500590043776327044061606672772601779043004206072154108915114385) (734013574882559528257380129789349501668868703307519776665730273186670659888376241694761784340725510661926720416157999822108285091092928557005041973334969942016) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (315067858307307299141892696544380248861682887605344206891508132354744775098227486878332557023562042754710590520364372616306818360043629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (9532643829643630237108832854407136385309983159837919177477016534891826751797094047983919277152279359245801563846207789897510195988219851389675869783571038208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (734013574882559528257380129789349501668868703307519776665730273186670659888376241694761784340725510661926720416157999822108285091092928557005041973334969942016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((78937782700669194947127318793086673421163124197570418761668089121446339026498659283391792496717094922511206735665506749210496241168440 : Int) * 9532643829643630237108832854407136385309983159837919177477016534891826751797094047983919277152279359245801563846207789897510195988219851389675869783571038208 + (33859169855514337264630732685026786172962720910327955994894849765488922983660467433643118095673563672218184872649970011066861981834724451904296875 : Int) * 315067858307307299141892696544380248861682887605344206891508132354744775098227486878332557023562042754710590520364372616306818360043629) * (734013574882559528257380129789349501668868703307519776665730273186670659888376241694761784340725510661926720416157999822108285091092928557005041973334969942016 : Int) = (183901348698438367971528314404610382039398976068036826966130666106325158829205723181957461135494540776777505132565662077060867983483339749408619719702176833135 : Int) * 315067858307307299141892696544380248861682887605344206891508132354744775098227486878332557023562042754710590520364372616306818360043629 * 9532643829643630237108832854407136385309983159837919177477016534891826751797094047983919277152279359245801563846207789897510195988219851389675869783571038208 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogP6) / ((1 : Rat) - (q11EdgeS004G011082P08LogY ^ 2))))) = N3.frac (183901348698438367971528314404610382039398976068036826966130666106325158829205723181957461135494540776777505132565662077060867983483339749408619719702176833135) (734013574882559528257380129789349501668868703307519776665730273186670659888376241694761784340725510661926720416157999822108285091092928557005041973334969942016) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (734013574882559528257380129789349501668868703307519776665730273186670659888376241694761784340725510661926720416157999822108285091092928557005041973334969942016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1412566509686 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734013574882559528257380129789349501668868703307519776665730273186670659888376241694761784340725510661926720416157999822108285091092928557005041973334969942016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((183901348698438367971528314404610382039398976068036826966130666106325158829205723181957461135494540776777505132565662077060867983483339749408619719702176833135 : Int) * 1412566509686 + (1 : Int) * 734013574882559528257380129789349501668868703307519776665730273186670659888376241694761784340725510661926720416157999822108285091092928557005041973334969942016) * (734013574882559528257380129789349501668868703307519776665730273186670659888376241694761784340725510661926720416157999822108285091092928557005041973334969942016 : Int) = (183901348698957999132149362763382804949555532374513346350369180201719239564661083801275385837079452442733954697388101399773116022801328514013368419742429191791 : Int) * 734013574882559528257380129789349501668868703307519776665730273186670659888376241694761784340725510661926720416157999822108285091092928557005041973334969942016 * 1412566509686 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogP6) / ((1 : Rat) - (q11EdgeS004G011082P08LogY ^ 2))))) + ((q11EdgeS004G011082P08LogUp - q11EdgeS004G011082P08LogDown) / q11EdgeS004G011082P08LogDown)) = N3.frac (183901348698957999132149362763382804949555532374513346350369180201719239564661083801275385837079452442733954697388101399773116022801328514013368419742429191791) (734013574882559528257380129789349501668868703307519776665730273186670659888376241694761784340725510661926720416157999822108285091092928557005041973334969942016) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G011082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (734013574882559528257380129789349501668868703307519776665730273186670659888376241694761784340725510661926720416157999822108285091092928557005041973334969942016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (734013574882559528257380129789349501668868703307519776665730273186670659888376241694761784340725510661926720416157999822108285091092928557005041973334969942016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((183901348698957999132149362763382804949555532374513346350369180201719239564661083801275385837079452442733954697388101399773116022801328514013368419742429191791 : Int) * 1 + (0 : Int) * 734013574882559528257380129789349501668868703307519776665730273186670659888376241694761784340725510661926720416157999822108285091092928557005041973334969942016) * (734013574882559528257380129789349501668868703307519776665730273186670659888376241694761784340725510661926720416157999822108285091092928557005041973334969942016 : Int) = (183901348698957999132149362763382804949555532374513346350369180201719239564661083801275385837079452442733954697388101399773116022801328514013368419742429191791 : Int) * 734013574882559528257380129789349501668868703307519776665730273186670659888376241694761784340725510661926720416157999822108285091092928557005041973334969942016 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogP6) / ((1 : Rat) - (q11EdgeS004G011082P08LogY ^ 2))))) + ((q11EdgeS004G011082P08LogUp - q11EdgeS004G011082P08LogDown) / q11EdgeS004G011082P08LogDown)) + ((q11EdgeS004G011082P08LogK : Rat) * L2.hi)) = N3.frac (183901348698957999132149362763382804949555532374513346350369180201719239564661083801275385837079452442733954697388101399773116022801328514013368419742429191791) (734013574882559528257380129789349501668868703307519776665730273186670659888376241694761784340725510661926720416157999822108285091092928557005041973334969942016) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (734013574882559528257380129789349501668868703307519776665730273186670659888376241694761784340725510661926720416157999822108285091092928557005041973334969942016 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (275474021422 : Int) * 734013574882559528257380129789349501668868703307519776665730273186670659888376241694761784340725510661926720416157999822108285091092928557005041973334969942016 ≤ (183901348693224055813779106465857249205904850997400567945940160883111351965320429042473749150713500590043776327044061606672772601779043004206072154108915114385 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 651547447925193477185105671459164185685570396043518054182258699904088704498359605786535114472678188731357109695076150373753584333001127983113321622218901291008 rfl
  have hInt114 : (183901348693224055813779106465857249205904850997400567945940160883111351965320429042473749150713500590043776327044061606672772601779043004206072154108915114385 : Int) * 1099511627776 < ((275474021422 : Int)+1) * 734013574882559528257380129789349501668868703307519776665730273186670659888376241694761784340725510661926720416157999822108285091092928557005041973334969942016 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82466126957366051072274458330185315983298307264001722483471573282581955390016635908226669868047321930569610721081849448354700758091800573891720351116068651007 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogP6) / ((1 : Rat) - (q11EdgeS004G011082P08LogY ^ 2))))) + ((q11EdgeS004G011082P08LogK : Rat) * L2.lo))) = N3.frac (275474021422) 1099511627776 := root129_rdn_cert (275474021422 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (734013574882559528257380129789349501668868703307519776665730273186670659888376241694761784340725510661926720416157999822108285091092928557005041973334969942016 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((275474021432 : Int)-1) * 734013574882559528257380129789349501668868703307519776665730273186670659888376241694761784340725510661926720416157999822108285091092928557005041973334969942016 < (183901348698957999132149362763382804949555532374513346350369180201719239564661083801275385837079452442733954697388101399773116022801328514013368419742429191791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 349962625538757228023323260015405528346552360859571143044595101847940983686601646652865562981169577358778784001131000527604657373203100078259094969886095441919 rfl
  have hInt118 : (183901348698957999132149362763382804949555532374513346350369180201719239564661083801275385837079452442733954697388101399773116022801328514013368419742429191791 : Int) * 1099511627776 ≤ (275474021432 : Int) * 734013574882559528257380129789349501668868703307519776665730273186670659888376241694761784340725510661926720416157999822108285091092928557005041973334969942016 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384050949343802300234056869773943973322316342447948633621135171338729676201774595041896221359555933303147936415026999294503627717889828478745947003448874500096 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogP6) / ((1 : Rat) - (q11EdgeS004G011082P08LogY ^ 2))))) + ((q11EdgeS004G011082P08LogUp - q11EdgeS004G011082P08LogDown) / q11EdgeS004G011082P08LogDown)) + ((q11EdgeS004G011082P08LogK : Rat) * L2.hi))) = N3.frac (275474021432) 1099511627776 := root129_rup_cert (275474021432 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G011082P08LogPositive.lo = N3.frac (137737010711) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G011082P08LogPositive.hi = N3.frac (34434252679) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (275474021422 : Int) * 549755813888 = (137737010711 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogP6) / ((1 : Rat) - (q11EdgeS004G011082P08LogY ^ 2))))) + ((q11EdgeS004G011082P08LogK : Rat) * L2.lo))) = q11EdgeS004G011082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (275474021432 : Int) * 137438953472 = (34434252679 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G011082P08LogY * q11EdgeS004G011082P08LogP6) / ((1 : Rat) - (q11EdgeS004G011082P08LogY ^ 2))))) + ((q11EdgeS004G011082P08LogUp - q11EdgeS004G011082P08LogDown) / q11EdgeS004G011082P08LogDown)) + ((q11EdgeS004G011082P08LogK : Rat) * L2.hi))) = q11EdgeS004G011082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G011082P08LogValue : QI := ⟨((137737010711 : Rat) / 549755813888), ((34434252679 : Rat) / 137438953472)⟩
theorem q11EdgeS004G011082P08LogValue_exact : logI q11EdgeS004G011082P08LogArgument = q11EdgeS004G011082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G011082P08LogArgument q11EdgeS004G011082P08LogK q11EdgeS004G011082P08LogPositive q11EdgeS004G011082P08LogValue q11EdgeS004G011082P08LogK_exact q11EdgeS004G011082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P08LogArgument = N3.frac (39351931592696630658376844395836613751177281) (30630703803961495498646065639406082025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30630703803961495498646065639406082025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30630703803961495498646065639406082024999999 rfl
  have hInt7 : (0 : Int) * 30630703803961495498646065639406082025000000 < (39351931592696630658376844395836613751177281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39351931592696630658376844395836613751177280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G011082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082P08LogPositive.lo = N3.frac (137737010711) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G011082P08LogPositive.hi = N3.frac (34434252679) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G011082P08LogValue.lo = N3.frac (137737010711) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G011082P08LogValue.hi = N3.frac (34434252679) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137737010711 : Int) * 549755813888 = (137737010711 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G011082P08LogPositive.lo = q11EdgeS004G011082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (34434252679 : Int) * 137438953472 = (34434252679 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G011082P08LogPositive.hi = q11EdgeS004G011082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G011082P08AtanMagnitude : Rat := ((5033591385458958664159 : Rat) / 3743646532050000000000)
def q11EdgeS004G011082P08AtanReduced : Rat := ((3743646532050000000000 : Rat) / 5033591385458958664159)
def q11EdgeS004G011082P08AtanRatio : Rat := ((-126188028176875992477 : Rat) / 31365305137985834656636)
def q11EdgeS004G011082P08AtanDown : Rat := ((-4423524773 : Rat) / 1099511627776)
def q11EdgeS004G011082P08AtanUp : Rat := ((-1105881193 : Rat) / 274877906944)
def q11EdgeS004G011082P08AtanIndex : Nat := 3
theorem q11EdgeS004G011082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G011082P08AtanArgument = q11EdgeS004G011082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G011082P08AtanArgument = N3.frac (5033591385458958664159) (3743646532050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt5 : (0 : Int) * 3743646532050000000000 ≤ (5033591385458958664159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5033591385458958664159 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G011082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G011082P08AtanMagnitude = N3.frac (5033591385458958664159) (3743646532050000000000) := rfl
  have hInt8 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5033591385458958664159 : Int) * 3743646532050000000000 = (5033591385458958664159 : Int) * 3743646532050000000000 := rfl
  have hBridge11 : q11EdgeS004G011082P08AtanArgument = q11EdgeS004G011082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G011082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G011082P08AtanMagnitude = q11EdgeS004G011082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G011082P08AtanMagnitude = N3.frac (5033591385458958664159) (3743646532050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt5 : (1 : Int) * 3743646532050000000000 < (5033591385458958664159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1289944853408958664158 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G011082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5033591385458958664159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5033591385458958664159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3743646532050000000000 * (5033591385458958664159 : Int) = (3743646532050000000000 : Int) * 1 * (5033591385458958664159 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G011082P08AtanMagnitude) = N3.frac (3743646532050000000000) (5033591385458958664159) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G011082P08AtanReduced = N3.frac (3743646532050000000000) (5033591385458958664159) := rfl
  have hInt14 : (5033591385458958664159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5033591385458958664159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3743646532050000000000 : Int) * 5033591385458958664159 = (3743646532050000000000 : Int) * 5033591385458958664159 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G011082P08AtanMagnitude) = q11EdgeS004G011082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G011082P08AtanIndex_exact : atIdx q11EdgeS004G011082P08AtanReduced = q11EdgeS004G011082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G011082P08AtanReduced = N3.frac (3743646532050000000000) (5033591385458958664159) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5033591385458958664159 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5033591385458958664158 rfl
  have hInt12 : (1 : Int) * 5033591385458958664159 ≤ (3743646532050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24915580870941041335841 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G011082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (5033591385458958664159 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5033591385458958664158 rfl
  have hInt24 : (3 : Int) * 5033591385458958664159 ≤ (3743646532050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14848398100023124007523 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G011082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (5033591385458958664159 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5033591385458958664158 rfl
  have hInt36 : (5 : Int) * 5033591385458958664159 ≤ (3743646532050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4781215329105206679205 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G011082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G011082P08AtanIndex]
theorem q11EdgeS004G011082P08AtanRatio_exact : (q11EdgeS004G011082P08AtanReduced - (q11EdgeS004G011082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G011082P08AtanReduced * ((q11EdgeS004G011082P08AtanIndex : Rat) / 4)) = q11EdgeS004G011082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G011082P08AtanReduced = N3.frac (3743646532050000000000) (5033591385458958664159) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G011082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G011082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G011082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G011082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5033591385458958664159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20134365541835834656636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3743646532050000000000 : Int) * 4 - (3 : Int) * 5033591385458958664159) * (20134365541835834656636 : Int) = (-126188028176875992477 : Int) * 5033591385458958664159 * 4 := rfl
  have hBridge16 : (q11EdgeS004G011082P08AtanReduced - ((q11EdgeS004G011082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-126188028176875992477) (20134365541835834656636) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5033591385458958664159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5033591385458958664159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3743646532050000000000 : Int) * (3 : Int) * (5033591385458958664159 : Int) = (2807734899037500000000 : Int) * 5033591385458958664159 * 4 := rfl
  have hBridge22 : (q11EdgeS004G011082P08AtanReduced * ((q11EdgeS004G011082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (2807734899037500000000) (5033591385458958664159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5033591385458958664159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5033591385458958664159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5033591385458958664159 + (2807734899037500000000 : Int) * 1) * (5033591385458958664159 : Int) = (7841326284496458664159 : Int) * 1 * 5033591385458958664159 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G011082P08AtanReduced * ((q11EdgeS004G011082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7841326284496458664159) (5033591385458958664159) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (20134365541835834656636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5033591385458958664159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31365305137985834656636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7841326284496458664159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-126188028176875992477 : Int) * 5033591385458958664159 * (31365305137985834656636 : Int) = (-126188028176875992477 : Int) * 20134365541835834656636 * (7841326284496458664159 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G011082P08AtanReduced - ((q11EdgeS004G011082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G011082P08AtanReduced * ((q11EdgeS004G011082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-126188028176875992477) (31365305137985834656636) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G011082P08AtanRatio = N3.frac (-126188028176875992477) (31365305137985834656636) := rfl
  have hInt35 : (31365305137985834656636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (31365305137985834656636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-126188028176875992477 : Int) * 31365305137985834656636 = (-126188028176875992477 : Int) * 31365305137985834656636 := rfl
  have hBridge38 : ((q11EdgeS004G011082P08AtanReduced - ((q11EdgeS004G011082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G011082P08AtanReduced * ((q11EdgeS004G011082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G011082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G011082P08AtanDown_exact : rdn q11EdgeS004G011082P08AtanRatio = q11EdgeS004G011082P08AtanDown := by
  have hBridge1 : q11EdgeS004G011082P08AtanRatio = N3.frac (-126188028176875992477) (31365305137985834656636) := rfl
  have hInt2 : 0 < (31365305137985834656636 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-4423524773 : Int) * 31365305137985834656636 ≤ (-126188028176875992477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23983846795829494602476 rfl
  have hInt4 : (-126188028176875992477 : Int) * 1099511627776 < ((-4423524773 : Int)+1) * 31365305137985834656636 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7381458342156340054159 rfl
  have hBridge5 : (rdn q11EdgeS004G011082P08AtanRatio) = N3.frac (-4423524773) 1099511627776 := root129_rdn_cert (-4423524773 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G011082P08AtanDown = N3.frac (-4423524773) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-4423524773 : Int) * 1099511627776 = (-4423524773 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G011082P08AtanRatio) = q11EdgeS004G011082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G011082P08AtanUp_exact : rup q11EdgeS004G011082P08AtanRatio = q11EdgeS004G011082P08AtanUp := by
  have hBridge1 : q11EdgeS004G011082P08AtanRatio = N3.frac (-126188028176875992477) (31365305137985834656636) := rfl
  have hInt2 : 0 < (31365305137985834656636 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-4423524772 : Int)-1) * 31365305137985834656636 < (-126188028176875992477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23983846795829494602475 rfl
  have hInt4 : (-126188028176875992477 : Int) * 1099511627776 ≤ (-4423524772 : Int) * 31365305137985834656636 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7381458342156340054160 rfl
  have hBridge5 : (rup q11EdgeS004G011082P08AtanRatio) = N3.frac (-4423524772) 1099511627776 := root129_rup_cert (-4423524772 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G011082P08AtanUp = N3.frac (-1105881193) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-4423524772 : Int) * 274877906944 = (-1105881193 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G011082P08AtanRatio) = q11EdgeS004G011082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G011082P08AtanH0 : Rat := ((8947447553568855705054207272237526858751463813945515639281338626574448601830613865970215089802414525802111525469514092313053 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G011082P08AtanH1 : Rat := ((2467041067741703120750766352830883866297818791637855872668888676008447068264124183761659413550083803 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G011082P08AtanH2 : Rat := ((1224410860040984675668065943129794627689745297351019705378268612482560170413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G011082P08AtanH3 : Rat := ((144686840627723303771009891543044989655070846219599 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G011082P08AtanH4 : Rat := ((13298007907618164819454175 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G011082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G011082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G011082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G011082P08AtanP1 : Rat := ((19567571417344701529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G011082P08AtanP2 : Rat := ((382889851172885331461632012330094937841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G011082P08AtanP3 : Rat := ((7492224507801917654465077413739053634079473868485952658889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G011082P08AtanP4 : Rat := ((146604638131194278636749124670398794848462707370064345464074200172253653741281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G011082P08AtanP5 : Rat := ((2868696726746120305648700268142404462931323804748928746283572668367577662790533106385633131118649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G011082P08AtanP6 : Rat := ((56133428075307687256401493874278603573799604523885678134639134722147833290316614025093878204421736811985288790714321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G011082P08AtanH6_exact : hsum (-q11EdgeS004G011082P08AtanDown ^ 2) 6 0 = q11EdgeS004G011082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G011082P08AtanDown = N3.frac (-4423524773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4423524773 : Int) * (-4423524773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19567571417344701529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082P08AtanDown * q11EdgeS004G011082P08AtanDown) = N3.frac (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P08AtanDown ^ 2) = (q11EdgeS004G011082P08AtanDown * q11EdgeS004G011082P08AtanDown) := pow_two q11EdgeS004G011082P08AtanDown
  have hBridge8 : (q11EdgeS004G011082P08AtanDown ^ 2) = N3.frac (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P08AtanDown ^ 2)) = N3.frac (-19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G011082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G011082P08AtanH5_exact : hsum (-q11EdgeS004G011082P08AtanDown ^ 2) 5 1 = q11EdgeS004G011082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G011082P08AtanDown = N3.frac (-4423524773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4423524773 : Int) * (-4423524773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19567571417344701529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082P08AtanDown * q11EdgeS004G011082P08AtanDown) = N3.frac (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P08AtanDown ^ 2) = (q11EdgeS004G011082P08AtanDown * q11EdgeS004G011082P08AtanDown) := pow_two q11EdgeS004G011082P08AtanDown
  have hBridge8 : (q11EdgeS004G011082P08AtanDown ^ 2) = N3.frac (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P08AtanDown ^ 2)) = N3.frac (-19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-19567571417344701529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P08AtanDown ^ 2)) * q11EdgeS004G011082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G011082P08AtanDown ^ 2)) * q11EdgeS004G011082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G011082P08AtanDown ^ 2)) * q11EdgeS004G011082P08AtanH6)) = q11EdgeS004G011082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P08AtanDown ^ 2) 5 0 q11EdgeS004G011082P08AtanH6 q11EdgeS004G011082P08AtanH5 q11EdgeS004G011082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d5706e9ad5152f99 : q11EdgeS004G011082P08AtanH4 = N3.frac (13298007907618164819454175) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G011082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P08AtanH4_exact : hsum (-q11EdgeS004G011082P08AtanDown ^ 2) 4 2 = q11EdgeS004G011082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G011082P08AtanDown = N3.frac (-4423524773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4423524773 : Int) * (-4423524773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19567571417344701529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082P08AtanDown * q11EdgeS004G011082P08AtanDown) = N3.frac (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P08AtanDown ^ 2) = (q11EdgeS004G011082P08AtanDown * q11EdgeS004G011082P08AtanDown) := pow_two q11EdgeS004G011082P08AtanDown
  have hBridge8 : (q11EdgeS004G011082P08AtanDown ^ 2) = N3.frac (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P08AtanDown ^ 2)) = N3.frac (-19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P08AtanH4 = N3.frac (13298007907618164819454175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d5706e9ad5152f99
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-19567571417344701529 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-19567571417344701529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P08AtanDown ^ 2)) * q11EdgeS004G011082P08AtanH5) = N3.frac (-19567571417344701529) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-19567571417344701529 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298007907618164819454175 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G011082P08AtanDown ^ 2)) * q11EdgeS004G011082P08AtanH5)) = N3.frac (13298007907618164819454175) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298007907618164819454175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298007907618164819454175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G011082P08AtanDown ^ 2)) * q11EdgeS004G011082P08AtanH5)) = q11EdgeS004G011082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P08AtanDown ^ 2) 4 1 q11EdgeS004G011082P08AtanH5 q11EdgeS004G011082P08AtanH4 q11EdgeS004G011082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_194f3c7ec02c92a9 : q11EdgeS004G011082P08AtanH3 = N3.frac (144686840627723303771009891543044989655070846219599) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G011082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P08AtanH3_exact : hsum (-q11EdgeS004G011082P08AtanDown ^ 2) 3 3 = q11EdgeS004G011082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G011082P08AtanDown = N3.frac (-4423524773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4423524773 : Int) * (-4423524773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19567571417344701529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082P08AtanDown * q11EdgeS004G011082P08AtanDown) = N3.frac (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P08AtanDown ^ 2) = (q11EdgeS004G011082P08AtanDown * q11EdgeS004G011082P08AtanDown) := pow_two q11EdgeS004G011082P08AtanDown
  have hBridge8 : (q11EdgeS004G011082P08AtanDown ^ 2) = N3.frac (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P08AtanDown ^ 2)) = N3.frac (-19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P08AtanH3 = N3.frac (144686840627723303771009891543044989655070846219599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_194f3c7ec02c92a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P08AtanH4 = N3.frac (13298007907618164819454175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d5706e9ad5152f99
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-19567571417344701529 : Int) * (13298007907618164819454175 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-260209719440733022129556552432755838067933575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P08AtanDown ^ 2)) * q11EdgeS004G011082P08AtanH4) = N3.frac (-260209719440733022129556552432755838067933575) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-260209719440733022129556552432755838067933575 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144686840627723303771009891543044989655070846219599 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G011082P08AtanDown ^ 2)) * q11EdgeS004G011082P08AtanH4)) = N3.frac (144686840627723303771009891543044989655070846219599) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144686840627723303771009891543044989655070846219599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144686840627723303771009891543044989655070846219599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G011082P08AtanDown ^ 2)) * q11EdgeS004G011082P08AtanH4)) = q11EdgeS004G011082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P08AtanDown ^ 2) 3 2 q11EdgeS004G011082P08AtanH4 q11EdgeS004G011082P08AtanH3 q11EdgeS004G011082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7c201baa0ee0c73c : q11EdgeS004G011082P08AtanH2 = N3.frac (1224410860040984675668065943129794627689745297351019705378268612482560170413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G011082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P08AtanH2_exact : hsum (-q11EdgeS004G011082P08AtanDown ^ 2) 2 4 = q11EdgeS004G011082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G011082P08AtanDown = N3.frac (-4423524773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4423524773 : Int) * (-4423524773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19567571417344701529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082P08AtanDown * q11EdgeS004G011082P08AtanDown) = N3.frac (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P08AtanDown ^ 2) = (q11EdgeS004G011082P08AtanDown * q11EdgeS004G011082P08AtanDown) := pow_two q11EdgeS004G011082P08AtanDown
  have hBridge8 : (q11EdgeS004G011082P08AtanDown ^ 2) = N3.frac (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P08AtanDown ^ 2)) = N3.frac (-19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P08AtanH2 = N3.frac (1224410860040984675668065943129794627689745297351019705378268612482560170413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7c201baa0ee0c73c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P08AtanH3 = N3.frac (144686840627723303771009891543044989655070846219599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_194f3c7ec02c92a9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-19567571417344701529 : Int) * (144686840627723303771009891543044989655070846219599 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2831170087132946631844977009580755740208636756846520000897002645066871 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P08AtanDown ^ 2)) * q11EdgeS004G011082P08AtanH3) = N3.frac (-2831170087132946631844977009580755740208636756846520000897002645066871) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2831170087132946631844977009580755740208636756846520000897002645066871 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224410860040984675668065943129794627689745297351019705378268612482560170413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G011082P08AtanDown ^ 2)) * q11EdgeS004G011082P08AtanH3)) = N3.frac (1224410860040984675668065943129794627689745297351019705378268612482560170413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224410860040984675668065943129794627689745297351019705378268612482560170413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224410860040984675668065943129794627689745297351019705378268612482560170413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G011082P08AtanDown ^ 2)) * q11EdgeS004G011082P08AtanH3)) = q11EdgeS004G011082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P08AtanDown ^ 2) 2 3 q11EdgeS004G011082P08AtanH3 q11EdgeS004G011082P08AtanH2 q11EdgeS004G011082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_91d6ac3e9003e2ee : q11EdgeS004G011082P08AtanH1 = N3.frac (2467041067741703120750766352830883866297818791637855872668888676008447068264124183761659413550083803) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G011082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P08AtanH1_exact : hsum (-q11EdgeS004G011082P08AtanDown ^ 2) 1 5 = q11EdgeS004G011082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G011082P08AtanDown = N3.frac (-4423524773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4423524773 : Int) * (-4423524773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19567571417344701529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082P08AtanDown * q11EdgeS004G011082P08AtanDown) = N3.frac (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P08AtanDown ^ 2) = (q11EdgeS004G011082P08AtanDown * q11EdgeS004G011082P08AtanDown) := pow_two q11EdgeS004G011082P08AtanDown
  have hBridge8 : (q11EdgeS004G011082P08AtanDown ^ 2) = N3.frac (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P08AtanDown ^ 2)) = N3.frac (-19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P08AtanH1 = N3.frac (2467041067741703120750766352830883866297818791637855872668888676008447068264124183761659413550083803) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_91d6ac3e9003e2ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P08AtanH2 = N3.frac (1224410860040984675668065943129794627689745297351019705378268612482560170413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7c201baa0ee0c73c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-19567571417344701529 : Int) * (1224410860040984675668065943129794627689745297351019705378268612482560170413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-23958746948024415483717794948826068304931684078076619944381026216715012515651514861796861661477 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P08AtanDown ^ 2)) * q11EdgeS004G011082P08AtanH2) = N3.frac (-23958746948024415483717794948826068304931684078076619944381026216715012515651514861796861661477) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-23958746948024415483717794948826068304931684078076619944381026216715012515651514861796861661477 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467041067741703120750766352830883866297818791637855872668888676008447068264124183761659413550083803 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G011082P08AtanDown ^ 2)) * q11EdgeS004G011082P08AtanH2)) = N3.frac (2467041067741703120750766352830883866297818791637855872668888676008447068264124183761659413550083803) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467041067741703120750766352830883866297818791637855872668888676008447068264124183761659413550083803 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467041067741703120750766352830883866297818791637855872668888676008447068264124183761659413550083803 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G011082P08AtanDown ^ 2)) * q11EdgeS004G011082P08AtanH2)) = q11EdgeS004G011082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P08AtanDown ^ 2) 1 4 q11EdgeS004G011082P08AtanH2 q11EdgeS004G011082P08AtanH1 q11EdgeS004G011082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2ede961589e460a4 : q11EdgeS004G011082P08AtanH0 = N3.frac (8947447553568855705054207272237526858751463813945515639281338626574448601830613865970215089802414525802111525469514092313053) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G011082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P08AtanH0_exact : hsum (-q11EdgeS004G011082P08AtanDown ^ 2) 0 6 = q11EdgeS004G011082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G011082P08AtanDown = N3.frac (-4423524773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4423524773 : Int) * (-4423524773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19567571417344701529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082P08AtanDown * q11EdgeS004G011082P08AtanDown) = N3.frac (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P08AtanDown ^ 2) = (q11EdgeS004G011082P08AtanDown * q11EdgeS004G011082P08AtanDown) := pow_two q11EdgeS004G011082P08AtanDown
  have hBridge8 : (q11EdgeS004G011082P08AtanDown ^ 2) = N3.frac (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P08AtanDown ^ 2)) = N3.frac (-19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P08AtanH0 = N3.frac (8947447553568855705054207272237526858751463813945515639281338626574448601830613865970215089802414525802111525469514092313053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2ede961589e460a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P08AtanH1 = N3.frac (2467041067741703120750766352830883866297818791637855872668888676008447068264124183761659413550083803) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_91d6ac3e9003e2ee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-19567571417344701529 : Int) * (2467041067741703120750766352830883866297818791637855872668888676008447068264124183761659413550083803 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-48274002282558103552658752909285800966758207743832676896043838895408457740873421506059313263060123292965416055972234787 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P08AtanDown ^ 2)) * q11EdgeS004G011082P08AtanH1) = N3.frac (-48274002282558103552658752909285800966758207743832676896043838895408457740873421506059313263060123292965416055972234787) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-48274002282558103552658752909285800966758207743832676896043838895408457740873421506059313263060123292965416055972234787 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947447553568855705054207272237526858751463813945515639281338626574448601830613865970215089802414525802111525469514092313053 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G011082P08AtanDown ^ 2)) * q11EdgeS004G011082P08AtanH1)) = N3.frac (8947447553568855705054207272237526858751463813945515639281338626574448601830613865970215089802414525802111525469514092313053) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947447553568855705054207272237526858751463813945515639281338626574448601830613865970215089802414525802111525469514092313053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947447553568855705054207272237526858751463813945515639281338626574448601830613865970215089802414525802111525469514092313053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G011082P08AtanDown ^ 2)) * q11EdgeS004G011082P08AtanH1)) = q11EdgeS004G011082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P08AtanDown ^ 2) 0 5 q11EdgeS004G011082P08AtanH1 q11EdgeS004G011082P08AtanH0 q11EdgeS004G011082P08AtanH1_exact hBridge33
theorem q11EdgeS004G011082P08AtanP0_exact : (q11EdgeS004G011082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G011082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G011082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G011082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_068619cd32cdeba0 : q11EdgeS004G011082P08AtanP1 = N3.frac (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G011082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P08AtanP1_exact : (q11EdgeS004G011082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G011082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G011082P08AtanP1 = N3.frac (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_068619cd32cdeba0
  have hBridge2 : q11EdgeS004G011082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G011082P08AtanDown = N3.frac (-4423524773) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4423524773 : Int) * (-4423524773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19567571417344701529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082P08AtanDown * q11EdgeS004G011082P08AtanDown) = N3.frac (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P08AtanDown ^ 2) = (q11EdgeS004G011082P08AtanDown * q11EdgeS004G011082P08AtanDown) := pow_two q11EdgeS004G011082P08AtanDown
  have hBridge10 : (q11EdgeS004G011082P08AtanDown ^ 2) = N3.frac (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (19567571417344701529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19567571417344701529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P08AtanP0 * (q11EdgeS004G011082P08AtanDown ^ 2)) = N3.frac (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19567571417344701529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (19567571417344701529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P08AtanP0 * (q11EdgeS004G011082P08AtanDown ^ 2)) = q11EdgeS004G011082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P08AtanDown ^ 2) 0 q11EdgeS004G011082P08AtanP0 q11EdgeS004G011082P08AtanP1 q11EdgeS004G011082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e52282060716c4f3 : q11EdgeS004G011082P08AtanP2 = N3.frac (382889851172885331461632012330094937841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G011082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P08AtanP2_exact : (q11EdgeS004G011082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G011082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G011082P08AtanP2 = N3.frac (382889851172885331461632012330094937841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e52282060716c4f3
  have hBridge2 : q11EdgeS004G011082P08AtanP1 = N3.frac (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_068619cd32cdeba0
  have hBridge3 : q11EdgeS004G011082P08AtanDown = N3.frac (-4423524773) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4423524773 : Int) * (-4423524773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19567571417344701529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082P08AtanDown * q11EdgeS004G011082P08AtanDown) = N3.frac (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P08AtanDown ^ 2) = (q11EdgeS004G011082P08AtanDown * q11EdgeS004G011082P08AtanDown) := pow_two q11EdgeS004G011082P08AtanDown
  have hBridge10 : (q11EdgeS004G011082P08AtanDown ^ 2) = N3.frac (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19567571417344701529 : Int) * (19567571417344701529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (382889851172885331461632012330094937841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P08AtanP1 * (q11EdgeS004G011082P08AtanDown ^ 2)) = N3.frac (382889851172885331461632012330094937841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (382889851172885331461632012330094937841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (382889851172885331461632012330094937841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P08AtanP1 * (q11EdgeS004G011082P08AtanDown ^ 2)) = q11EdgeS004G011082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P08AtanDown ^ 2) 1 q11EdgeS004G011082P08AtanP1 q11EdgeS004G011082P08AtanP2 q11EdgeS004G011082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_75ab8d9bfb35c3a4 : q11EdgeS004G011082P08AtanP3 = N3.frac (7492224507801917654465077413739053634079473868485952658889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G011082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P08AtanP3_exact : (q11EdgeS004G011082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G011082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G011082P08AtanP3 = N3.frac (7492224507801917654465077413739053634079473868485952658889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_75ab8d9bfb35c3a4
  have hBridge2 : q11EdgeS004G011082P08AtanP2 = N3.frac (382889851172885331461632012330094937841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e52282060716c4f3
  have hBridge3 : q11EdgeS004G011082P08AtanDown = N3.frac (-4423524773) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4423524773 : Int) * (-4423524773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19567571417344701529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082P08AtanDown * q11EdgeS004G011082P08AtanDown) = N3.frac (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P08AtanDown ^ 2) = (q11EdgeS004G011082P08AtanDown * q11EdgeS004G011082P08AtanDown) := pow_two q11EdgeS004G011082P08AtanDown
  have hBridge10 : (q11EdgeS004G011082P08AtanDown ^ 2) = N3.frac (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (382889851172885331461632012330094937841 : Int) * (19567571417344701529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (7492224507801917654465077413739053634079473868485952658889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P08AtanP2 * (q11EdgeS004G011082P08AtanDown ^ 2)) = N3.frac (7492224507801917654465077413739053634079473868485952658889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7492224507801917654465077413739053634079473868485952658889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (7492224507801917654465077413739053634079473868485952658889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P08AtanP2 * (q11EdgeS004G011082P08AtanDown ^ 2)) = q11EdgeS004G011082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P08AtanDown ^ 2) 2 q11EdgeS004G011082P08AtanP2 q11EdgeS004G011082P08AtanP3 q11EdgeS004G011082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e47cfbc1fea77b3a : q11EdgeS004G011082P08AtanP4 = N3.frac (146604638131194278636749124670398794848462707370064345464074200172253653741281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G011082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P08AtanP4_exact : (q11EdgeS004G011082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G011082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G011082P08AtanP4 = N3.frac (146604638131194278636749124670398794848462707370064345464074200172253653741281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e47cfbc1fea77b3a
  have hBridge2 : q11EdgeS004G011082P08AtanP3 = N3.frac (7492224507801917654465077413739053634079473868485952658889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_75ab8d9bfb35c3a4
  have hBridge3 : q11EdgeS004G011082P08AtanDown = N3.frac (-4423524773) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4423524773 : Int) * (-4423524773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19567571417344701529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082P08AtanDown * q11EdgeS004G011082P08AtanDown) = N3.frac (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P08AtanDown ^ 2) = (q11EdgeS004G011082P08AtanDown * q11EdgeS004G011082P08AtanDown) := pow_two q11EdgeS004G011082P08AtanDown
  have hBridge10 : (q11EdgeS004G011082P08AtanDown ^ 2) = N3.frac (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7492224507801917654465077413739053634079473868485952658889 : Int) * (19567571417344701529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (146604638131194278636749124670398794848462707370064345464074200172253653741281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P08AtanP3 * (q11EdgeS004G011082P08AtanDown ^ 2)) = N3.frac (146604638131194278636749124670398794848462707370064345464074200172253653741281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (146604638131194278636749124670398794848462707370064345464074200172253653741281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (146604638131194278636749124670398794848462707370064345464074200172253653741281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P08AtanP3 * (q11EdgeS004G011082P08AtanDown ^ 2)) = q11EdgeS004G011082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P08AtanDown ^ 2) 3 q11EdgeS004G011082P08AtanP3 q11EdgeS004G011082P08AtanP4 q11EdgeS004G011082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_78f089f55b879a04 : q11EdgeS004G011082P08AtanP5 = N3.frac (2868696726746120305648700268142404462931323804748928746283572668367577662790533106385633131118649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G011082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P08AtanP5_exact : (q11EdgeS004G011082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G011082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G011082P08AtanP5 = N3.frac (2868696726746120305648700268142404462931323804748928746283572668367577662790533106385633131118649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_78f089f55b879a04
  have hBridge2 : q11EdgeS004G011082P08AtanP4 = N3.frac (146604638131194278636749124670398794848462707370064345464074200172253653741281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e47cfbc1fea77b3a
  have hBridge3 : q11EdgeS004G011082P08AtanDown = N3.frac (-4423524773) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4423524773 : Int) * (-4423524773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19567571417344701529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082P08AtanDown * q11EdgeS004G011082P08AtanDown) = N3.frac (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P08AtanDown ^ 2) = (q11EdgeS004G011082P08AtanDown * q11EdgeS004G011082P08AtanDown) := pow_two q11EdgeS004G011082P08AtanDown
  have hBridge10 : (q11EdgeS004G011082P08AtanDown ^ 2) = N3.frac (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (146604638131194278636749124670398794848462707370064345464074200172253653741281 : Int) * (19567571417344701529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2868696726746120305648700268142404462931323804748928746283572668367577662790533106385633131118649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P08AtanP4 * (q11EdgeS004G011082P08AtanDown ^ 2)) = N3.frac (2868696726746120305648700268142404462931323804748928746283572668367577662790533106385633131118649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2868696726746120305648700268142404462931323804748928746283572668367577662790533106385633131118649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2868696726746120305648700268142404462931323804748928746283572668367577662790533106385633131118649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P08AtanP4 * (q11EdgeS004G011082P08AtanDown ^ 2)) = q11EdgeS004G011082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P08AtanDown ^ 2) 4 q11EdgeS004G011082P08AtanP4 q11EdgeS004G011082P08AtanP5 q11EdgeS004G011082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d4c0420eed35aaee : q11EdgeS004G011082P08AtanP6 = N3.frac (56133428075307687256401493874278603573799604523885678134639134722147833290316614025093878204421736811985288790714321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G011082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P08AtanP6_exact : (q11EdgeS004G011082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G011082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G011082P08AtanP6 = N3.frac (56133428075307687256401493874278603573799604523885678134639134722147833290316614025093878204421736811985288790714321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d4c0420eed35aaee
  have hBridge2 : q11EdgeS004G011082P08AtanP5 = N3.frac (2868696726746120305648700268142404462931323804748928746283572668367577662790533106385633131118649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_78f089f55b879a04
  have hBridge3 : q11EdgeS004G011082P08AtanDown = N3.frac (-4423524773) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4423524773 : Int) * (-4423524773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19567571417344701529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082P08AtanDown * q11EdgeS004G011082P08AtanDown) = N3.frac (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P08AtanDown ^ 2) = (q11EdgeS004G011082P08AtanDown * q11EdgeS004G011082P08AtanDown) := pow_two q11EdgeS004G011082P08AtanDown
  have hBridge10 : (q11EdgeS004G011082P08AtanDown ^ 2) = N3.frac (19567571417344701529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2868696726746120305648700268142404462931323804748928746283572668367577662790533106385633131118649 : Int) * (19567571417344701529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (56133428075307687256401493874278603573799604523885678134639134722147833290316614025093878204421736811985288790714321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P08AtanP5 * (q11EdgeS004G011082P08AtanDown ^ 2)) = N3.frac (56133428075307687256401493874278603573799604523885678134639134722147833290316614025093878204421736811985288790714321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56133428075307687256401493874278603573799604523885678134639134722147833290316614025093878204421736811985288790714321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (56133428075307687256401493874278603573799604523885678134639134722147833290316614025093878204421736811985288790714321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P08AtanP5 * (q11EdgeS004G011082P08AtanDown ^ 2)) = q11EdgeS004G011082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P08AtanDown ^ 2) 5 q11EdgeS004G011082P08AtanP5 q11EdgeS004G011082P08AtanP6 q11EdgeS004G011082P08AtanP5_exact hBridge19
def q11EdgeS004G011082P08AtanSeries : QI := ⟨((-622028997053296216643466176672942608882987941269577343116032033157855211283796719395297972947350159826136387147316207007282635486691298316235198318007962237917 : Rat) / (45045 * 2 ^ 520)), ((-622028996912677053194482306608637789931840921786391862891547949155045522268933202029743659740950142906208423079368172538675697283638248681600079308012158518307 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G011082P08AtanShifted : QI := ⟨((9429094814956766616186330885410285852678730862828875165004655602752406515011285288590073650208734377309691724745885463330868930434377679433746867157308247266500350011621575859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((9429094814970177104658658716236529870876441556210231991687741515509353773493069186049586428448411208112023488354316864076554802929682519260309386133969874256807080143933076301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G011082P08AtanPositive : QI := ⟨((13732278163490319825314309911628868586052991257721694566200040811163263380691632466559019519251476143374653337643536230333674412530049576146794385844645069886677839588212935859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((13732278163503730313860362682421453459518074016049850994788926044402215565894553793856477470920677256839343551906377807458791130368617387672662000481861400642028161483156157261 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G011082P08AtanValue : QI := ⟨((1023995375479 : Rat) / 1099511627776), ((1023995375481 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_52cd2089c5dc97ca : q11EdgeS004G011082P08AtanSeries.lo = N3.frac (-622028997053296216643466176672942608882987941269577343116032033157855211283796719395297972947350159826136387147316207007282635486691298316235198318007962237917) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_632e7aca8d80eb39 : q11EdgeS004G011082P08AtanSeries.hi = N3.frac (-622028996912677053194482306608637789931840921786391862891547949155045522268933202029743659740950142906208423079368172538675697283638248681600079308012158518307) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P08AtanSeries_exact : atser q11EdgeS004G011082P08AtanRatio = q11EdgeS004G011082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G011082P08AtanRatio q11EdgeS004G011082P08AtanDown q11EdgeS004G011082P08AtanUp q11EdgeS004G011082P08AtanH0 q11EdgeS004G011082P08AtanP6 q11EdgeS004G011082P08AtanSeries
    q11EdgeS004G011082P08AtanDown_exact q11EdgeS004G011082P08AtanUp_exact q11EdgeS004G011082P08AtanH0_exact q11EdgeS004G011082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P08AtanDown = N3.frac (-4423524773) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G011082P08AtanUp = N3.frac (-1105881193) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G011082P08AtanH0 = N3.frac (8947447553568855705054207272237526858751463813945515639281338626574448601830613865970215089802414525802111525469514092313053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2ede961589e460a4
  have hBridge7 : q11EdgeS004G011082P08AtanP6 = N3.frac (56133428075307687256401493874278603573799604523885678134639134722147833290316614025093878204421736811985288790714321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d4c0420eed35aaee
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-4423524773 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4423524772 rfl
  have hBridge11 : q11EdgeS004G011082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-4423524773 : Int) * (8947447553568855705054207272237526858751463813945515639281338626574448601830613865970215089802414525802111525469514092313053 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-39579255908330077772569667176619455199939972031001051302619933331253869519012933585916548129879400330100688028623216043619398816761969 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G011082P08AtanDown * q11EdgeS004G011082P08AtanH0) = N3.frac (-39579255908330077772569667176619455199939972031001051302619933331253869519012933585916548129879400330100688028623216043619398816761969) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G011082P08AtanDown) = N3.frac (4423524773) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-4423524773) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (4423524773 : Int) * (56133428075307687256401493874278603573799604523885678134639134722147833290316614025093878204421736811985288790714321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (248307609684537264176028410987079150412548884349011167448480641858705412327989643153482013887904310927502968277284011309374133 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G011082P08AtanDown) * q11EdgeS004G011082P08AtanP6) = N3.frac (248307609684537264176028410987079150412548884349011167448480641858705412327989643153482013887904310927502968277284011309374133) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (248307609684537264176028410987079150412548884349011167448480641858705412327989643153482013887904310927502968277284011309374133 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (248307609684537264176028410987079150412548884349011167448480641858705412327989643153482013887904310927502968277284011309374133 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G011082P08AtanDown) * q11EdgeS004G011082P08AtanP6) / (13 : Rat)) = N3.frac (248307609684537264176028410987079150412548884349011167448480641858705412327989643153482013887904310927502968277284011309374133) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-39579255908330077772569667176619455199939972031001051302619933331253869519012933585916548129879400330100688028623216043619398816761969 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (248307609684537264176028410987079150412548884349011167448480641858705412327989643153482013887904310927502968277284011309374133 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-622028997053296216643466176672942608882987941269577343116032033157855211283796719395297972947350159826136387147316207007282635486691298316235198318007962237917 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G011082P08AtanDown * q11EdgeS004G011082P08AtanH0) - (((-q11EdgeS004G011082P08AtanDown) * q11EdgeS004G011082P08AtanP6) / (13 : Rat))) = N3.frac (-622028997053296216643466176672942608882987941269577343116032033157855211283796719395297972947350159826136387147316207007282635486691298316235198318007962237917) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-39579255908330077772569667176619455199939972031001051302619933331253869519012933585916548129879400330100688028623216043619398816761969 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (248307609684537264176028410987079150412548884349011167448480641858705412327989643153482013887904310927502968277284011309374133 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-622028997053296216643466176671221837147874098028837466227891574645496247515258072004880002099269331318703418920262576651039458611963702746073620119633999496227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G011082P08AtanDown * q11EdgeS004G011082P08AtanH0) + (((-q11EdgeS004G011082P08AtanDown) * q11EdgeS004G011082P08AtanP6) / (13 : Rat))) = N3.frac (-622028997053296216643466176671221837147874098028837466227891574645496247515258072004880002099269331318703418920262576651039458611963702746073620119633999496227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-1105881193 : Int) * 1099511627776 - (-4423524773 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G011082P08AtanUp - q11EdgeS004G011082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-622028997053296216643466176671221837147874098028837466227891574645496247515258072004880002099269331318703418920262576651039458611963702746073620119633999496227 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-622028996912677053194482306608637789931840921786391862891547949155045522268933202029743659740950142906208423079368172538675697283638248681600079308012158518307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G011082P08AtanDown * q11EdgeS004G011082P08AtanH0) + (((-q11EdgeS004G011082P08AtanDown) * q11EdgeS004G011082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G011082P08AtanUp - q11EdgeS004G011082P08AtanDown)) = N3.frac (-622028996912677053194482306608637789931840921786391862891547949155045522268933202029743659740950142906208423079368172538675697283638248681600079308012158518307) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G011082P08AtanSeries.lo = N3.frac (-622028997053296216643466176672942608882987941269577343116032033157855211283796719395297972947350159826136387147316207007282635486691298316235198318007962237917) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52cd2089c5dc97ca
  have hBridge53 : q11EdgeS004G011082P08AtanSeries.hi = N3.frac (-622028996912677053194482306608637789931840921786391862891547949155045522268933202029743659740950142906208423079368172538675697283638248681600079308012158518307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_632e7aca8d80eb39
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-622028997053296216643466176672942608882987941269577343116032033157855211283796719395297972947350159826136387147316207007282635486691298316235198318007962237917 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-622028997053296216643466176672942608882987941269577343116032033157855211283796719395297972947350159826136387147316207007282635486691298316235198318007962237917 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G011082P08AtanDown * q11EdgeS004G011082P08AtanH0) - (((-q11EdgeS004G011082P08AtanDown) * q11EdgeS004G011082P08AtanP6) / (13 : Rat))) = q11EdgeS004G011082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-622028996912677053194482306608637789931840921786391862891547949155045522268933202029743659740950142906208423079368172538675697283638248681600079308012158518307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-622028996912677053194482306608637789931840921786391862891547949155045522268933202029743659740950142906208423079368172538675697283638248681600079308012158518307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G011082P08AtanDown * q11EdgeS004G011082P08AtanH0) + (((-q11EdgeS004G011082P08AtanDown) * q11EdgeS004G011082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G011082P08AtanUp - q11EdgeS004G011082P08AtanDown)) = q11EdgeS004G011082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_9be5c745aff60811 : q11EdgeS004G011082P08AtanShifted.lo = N3.frac (9429094814956766616186330885410285852678730862828875165004655602752406515011285288590073650208734377309691724745885463330868930434377679433746867157308247266500350011621575859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_55cc48d4c1ce1b17 : q11EdgeS004G011082P08AtanShifted.hi = N3.frac (9429094814970177104658658716236529870876441556210231991687741515509353773493069186049586428448411208112023488354316864076554802929682519260309386133969874256807080143933076301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P08AtanShifted_exact : atanS q11EdgeS004G011082P08AtanReduced = q11EdgeS004G011082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G011082P08AtanReduced q11EdgeS004G011082P08AtanRatio q11EdgeS004G011082P08AtanIndex q11EdgeS004G011082P08AtanSeries q11EdgeS004G011082P08AtanShifted
    q11EdgeS004G011082P08AtanIndex_exact q11EdgeS004G011082P08AtanRatio_exact q11EdgeS004G011082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G011082P08AtanSeries.lo = N3.frac (-622028997053296216643466176672942608882987941269577343116032033157855211283796719395297972947350159826136387147316207007282635486691298316235198318007962237917) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52cd2089c5dc97ca
  have hBridge9 : q11EdgeS004G011082P08AtanSeries.hi = N3.frac (-622028996912677053194482306608637789931840921786391862891547949155045522268933202029743659740950142906208423079368172538675697283638248681600079308012158518307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_632e7aca8d80eb39
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-622028997053296216643466176672942608882987941269577343116032033157855211283796719395297972947350159826136387147316207007282635486691298316235198318007962237917 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9429094814956766616186330885410285852678730862828875165004655602752406515011285288590073650208734377309691724745885463330868930434377679433746867157308247266500350011621575859 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G011082P08AtanSeries.lo) = N3.frac (9429094814956766616186330885410285852678730862828875165004655602752406515011285288590073650208734377309691724745885463330868930434377679433746867157308247266500350011621575859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-622028996912677053194482306608637789931840921786391862891547949155045522268933202029743659740950142906208423079368172538675697283638248681600079308012158518307 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9429094814970177104658658716236529870876441556210231991687741515509353773493069186049586428448411208112023488354316864076554802929682519260309386133969874256807080143933076301 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G011082P08AtanSeries.hi) = N3.frac (9429094814970177104658658716236529870876441556210231991687741515509353773493069186049586428448411208112023488354316864076554802929682519260309386133969874256807080143933076301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G011082P08AtanShifted.lo = N3.frac (9429094814956766616186330885410285852678730862828875165004655602752406515011285288590073650208734377309691724745885463330868930434377679433746867157308247266500350011621575859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9be5c745aff60811
  have hBridge21 : q11EdgeS004G011082P08AtanShifted.hi = N3.frac (9429094814970177104658658716236529870876441556210231991687741515509353773493069186049586428448411208112023488354316864076554802929682519260309386133969874256807080143933076301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55cc48d4c1ce1b17
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (9429094814956766616186330885410285852678730862828875165004655602752406515011285288590073650208734377309691724745885463330868930434377679433746867157308247266500350011621575859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9429094814956766616186330885410285852678730862828875165004655602752406515011285288590073650208734377309691724745885463330868930434377679433746867157308247266500350011621575859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G011082P08AtanSeries.lo) = q11EdgeS004G011082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (9429094814970177104658658716236529870876441556210231991687741515509353773493069186049586428448411208112023488354316864076554802929682519260309386133969874256807080143933076301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9429094814970177104658658716236529870876441556210231991687741515509353773493069186049586428448411208112023488354316864076554802929682519260309386133969874256807080143933076301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G011082P08AtanSeries.hi) = q11EdgeS004G011082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G011082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0885feb929e128a6 : q11EdgeS004G011082P08AtanPositive.lo = N3.frac (13732278163490319825314309911628868586052991257721694566200040811163263380691632466559019519251476143374653337643536230333674412530049576146794385844645069886677839588212935859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_05b169e7bb93fa09 : q11EdgeS004G011082P08AtanPositive.hi = N3.frac (13732278163503730313860362682421453459518074016049850994788926044402215565894553793856477470920677256839343551906377807458791130368617387672662000481861400642028161483156157261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P08AtanPositive_exact : atanP q11EdgeS004G011082P08AtanMagnitude = q11EdgeS004G011082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G011082P08AtanMagnitude q11EdgeS004G011082P08AtanReduced q11EdgeS004G011082P08AtanShifted q11EdgeS004G011082P08AtanPositive
    q11EdgeS004G011082P08AtanReduced_exact q11EdgeS004G011082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P08AtanMagnitude = N3.frac (5033591385458958664159) (3743646532050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt7 : (1 : Int) * 3743646532050000000000 < (5033591385458958664159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1289944853408958664158 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G011082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G011082P08AtanShifted.lo = N3.frac (9429094814956766616186330885410285852678730862828875165004655602752406515011285288590073650208734377309691724745885463330868930434377679433746867157308247266500350011621575859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9be5c745aff60811
  have hBridge24 : q11EdgeS004G011082P08AtanShifted.hi = N3.frac (9429094814970177104658658716236529870876441556210231991687741515509353773493069186049586428448411208112023488354316864076554802929682519260309386133969874256807080143933076301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55cc48d4c1ce1b17
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (9429094814970177104658658716236529870876441556210231991687741515509353773493069186049586428448411208112023488354316864076554802929682519260309386133969874256807080143933076301 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13732278163490319825314309911628868586052991257721694566200040811163263380691632466559019519251476143374653337643536230333674412530049576146794385844645069886677839588212935859 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G011082P08AtanShifted.hi) = N3.frac (13732278163490319825314309911628868586052991257721694566200040811163263380691632466559019519251476143374653337643536230333674412530049576146794385844645069886677839588212935859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (9429094814956766616186330885410285852678730862828875165004655602752406515011285288590073650208734377309691724745885463330868930434377679433746867157308247266500350011621575859 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13732278163503730313860362682421453459518074016049850994788926044402215565894553793856477470920677256839343551906377807458791130368617387672662000481861400642028161483156157261 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G011082P08AtanShifted.lo) = N3.frac (13732278163503730313860362682421453459518074016049850994788926044402215565894553793856477470920677256839343551906377807458791130368617387672662000481861400642028161483156157261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G011082P08AtanPositive.lo = N3.frac (13732278163490319825314309911628868586052991257721694566200040811163263380691632466559019519251476143374653337643536230333674412530049576146794385844645069886677839588212935859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0885feb929e128a6
  have hBridge46 : q11EdgeS004G011082P08AtanPositive.hi = N3.frac (13732278163503730313860362682421453459518074016049850994788926044402215565894553793856477470920677256839343551906377807458791130368617387672662000481861400642028161483156157261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05b169e7bb93fa09
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (13732278163490319825314309911628868586052991257721694566200040811163263380691632466559019519251476143374653337643536230333674412530049576146794385844645069886677839588212935859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13732278163490319825314309911628868586052991257721694566200040811163263380691632466559019519251476143374653337643536230333674412530049576146794385844645069886677839588212935859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G011082P08AtanShifted.hi) = q11EdgeS004G011082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (13732278163503730313860362682421453459518074016049850994788926044402215565894553793856477470920677256839343551906377807458791130368617387672662000481861400642028161483156157261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13732278163503730313860362682421453459518074016049850994788926044402215565894553793856477470920677256839343551906377807458791130368617387672662000481861400642028161483156157261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G011082P08AtanShifted.lo) = q11EdgeS004G011082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G011082P08AtanValue_exact : atanI q11EdgeS004G011082P08AtanArgument = q11EdgeS004G011082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G011082P08AtanArgument q11EdgeS004G011082P08AtanMagnitude q11EdgeS004G011082P08AtanPositive q11EdgeS004G011082P08AtanValue
    q11EdgeS004G011082P08AtanMagnitude_exact q11EdgeS004G011082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P08AtanArgument = N3.frac (5033591385458958664159) (3743646532050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt7 : (0 : Int) * 3743646532050000000000 ≤ (5033591385458958664159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5033591385458958664159 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G011082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082P08AtanPositive.lo = N3.frac (13732278163490319825314309911628868586052991257721694566200040811163263380691632466559019519251476143374653337643536230333674412530049576146794385844645069886677839588212935859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0885feb929e128a6
  have hBridge10 : q11EdgeS004G011082P08AtanPositive.hi = N3.frac (13732278163503730313860362682421453459518074016049850994788926044402215565894553793856477470920677256839343551906377807458791130368617387672662000481861400642028161483156157261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05b169e7bb93fa09
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1023995375479 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (13732278163490319825314309911628868586052991257721694566200040811163263380691632466559019519251476143374653337643536230333674412530049576146794385844645069886677839588212935859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12073862508050345202461508064976115852739881563900504546213954240171188171063145676459137705914799174366787005554798086569857722055208748651804317843563294543018649228970819584 rfl
  have hInt13 : (13732278163490319825314309911628868586052991257721694566200040811163263380691632466559019519251476143374653337643536230333674412530049576146794385844645069886677839588212935859 : Int) * 1099511627776 < ((1023995375479 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2671125485217825851012904924383804528419982532500480798013531727417846514841710856012552424967236101519382063097796253291161410055732004356914034682780897456981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS004G011082P08AtanPositive.lo) = N3.frac (1023995375479) 1099511627776 := root129_rdn_cert (1023995375479 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1023995375481 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (13732278163503730313860362682421453459518074016049850994788926044402215565894553793856477470920677256839343551906377807458791130368617387672662000481861400642028161483156157261 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12073862605324059702737118969844328579523312638423424701796206193678402932452744530705500126105972482195772312950332591383029433308943296091097503582463150377612876039151681535 rfl
  have hInt17 : (13732278163503730313860362682421453459518074016049850994788926044402215565894553793856477470920677256839343551906377807458791130368617387672662000481861400642028161483156157261 : Int) * 1099511627776 ≤ (1023995375481 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2671125387944111350737294019515591801636551457977560642431279773910631753452112001766190004776062793690396755702261748477989698801997456917620848943881041622387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS004G011082P08AtanPositive.hi) = N3.frac (1023995375481) 1099511627776 := root129_rup_cert (1023995375481 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G011082P08AtanValue.lo = N3.frac (1023995375479) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G011082P08AtanValue.hi = N3.frac (1023995375481) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1023995375479 : Int) * 1099511627776 = (1023995375479 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G011082P08AtanPositive.lo) = q11EdgeS004G011082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1023995375481 : Int) * 1099511627776 = (1023995375481 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G011082P08AtanPositive.hi) = q11EdgeS004G011082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G011082P08 : EV := ⟨⟨((-45519173729 : Rat) / 274877906944), ((-182076694909 : Rat) / 1099511627776)⟩, ⟨((137737010711 : Rat) / 1099511627776), ((34434252679 : Rat) / 274877906944)⟩, ⟨((1023995375479 : Rat) / 1099511627776), ((1023995375481 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G011082P08AtU_exact : edge q11EdgeS004G011082P08U q11EdgeS004G011082Y = q11EdgeS004G011082P08 := by
  refine q11Edge082_exact q11EdgeS004G011082P08U q11EdgeS004G011082Y q11EdgeS004G011082P08LogArgument q11EdgeS004G011082P08AtanArgument q11EdgeS004G011082P08LogValue q11EdgeS004G011082P08AtanValue q11EdgeS004G011082P08
    q11EdgeS004G011082P08LogArgument_exact q11EdgeS004G011082P08AtanArgument_exact q11EdgeS004G011082P08LogValue_exact q11EdgeS004G011082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P08U = N3.frac (5033591385458958664159) (5534501224497244205000) := rfl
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
  have hInt17 : 0 < (5534501224497244205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5534501224497244204999 rfl
  have hInt18 : (0 : Int) * 5534501224497244205000 ≤ (5033591385458958664159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5033591385458958664159 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G011082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1106900244899448841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1106900244899448840 rfl
  have hInt22 : (0 : Int) * 1106900244899448841 ≤ (748729306410000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 748729306410000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G011082P08LogValue.lo = N3.frac (137737010711) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G011082P08LogValue.hi = N3.frac (34434252679) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (137737010711 : Int) * (1099511627776 : Int) = (137737010711 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P08LogValue.lo) = N3.frac (137737010711) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (34434252679 : Int) * (274877906944 : Int) = (34434252679 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P08LogValue.hi) = N3.frac (34434252679) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G011082P08AtanValue.lo = N3.frac (1023995375479) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G011082P08AtanValue.hi = N3.frac (1023995375481) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((137737010711 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-961774617065 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P08LogValue.lo) - (1 : Rat)) = N3.frac (-961774617065) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1217049690055046036613146607616000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5033591385458958664159 : Int) * (-961774617065 : Int) * (1217049690055046036613146607616000 : Int) = (-968236085442294555699037233054667 : Int) * 5534501224497244205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P08LogValue.lo) - (1 : Rat))) = N3.frac (-968236085442294555699037233054667) (1217049690055046036613146607616000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (748729306410000000 : Int) * (1023995375479 : Int) * (9508200703555047161040207872 : Int) = (5989807400386243683753046875 : Int) * 1106900244899448841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G011082Y * q11EdgeS004G011082P08AtanValue.lo) = N3.frac (5989807400386243683753046875) (9508200703555047161040207872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1217049690055046036613146607616000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1217049690055046036613146607616000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-968236085442294555699037233054667 : Int) * 9508200703555047161040207872 + (5989807400386243683753046875 : Int) * 1217049690055046036613146607616000) * (1217049690055046036613146607616000 : Int) = (-201540738192855364178647233054667 : Int) * 1217049690055046036613146607616000 * 9508200703555047161040207872 := rfl
  have hBridge57 : ((q11EdgeS004G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P08AtanValue.lo)) = N3.frac (-201540738192855364178647233054667) (1217049690055046036613146607616000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((34434252679 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-240443654265 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P08LogValue.hi) - (1 : Rat)) = N3.frac (-240443654265) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (304262422513761509153286651904000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5033591385458958664159 : Int) * (-240443654265 : Int) * (304262422513761509153286651904000 : Int) = (-242059021359315241078394568597627 : Int) * 5534501224497244205000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P08LogValue.hi) - (1 : Rat))) = N3.frac (-242059021359315241078394568597627) (304262422513761509153286651904000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (748729306410000000 : Int) * (1023995375481 : Int) * (9508200703555047161040207872 : Int) = (5989807400397942579165703125 : Int) * 1106900244899448841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G011082Y * q11EdgeS004G011082P08AtanValue.hi) = N3.frac (5989807400397942579165703125) (9508200703555047161040207872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (304262422513761509153286651904000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (304262422513761509153286651904000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-242059021359315241078394568597627 : Int) * 9508200703555047161040207872 + (5989807400397942579165703125 : Int) * 304262422513761509153286651904000) * (304262422513761509153286651904000 : Int) = (-50385184546581078545092068597627 : Int) * 304262422513761509153286651904000 * 9508200703555047161040207872 := rfl
  have hBridge77 : ((q11EdgeS004G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P08AtanValue.hi)) = N3.frac (-50385184546581078545092068597627) (304262422513761509153286651904000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1217049690055046036613146607616000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-182076694916 : Int) * 1217049690055046036613146607616000 ≤ (-201540738192855364178647233054667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161922373349160312063448116625408 rfl
  have hInt80 : (-201540738192855364178647233054667 : Int) * 1099511627776 < ((-182076694916 : Int)+1) * 1217049690055046036613146607616000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1055127316705885724549698490990591 rfl
  have hBridge81 : (rdn ((q11EdgeS004G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P08AtanValue.lo))) = N3.frac (-182076694916) 1099511627776 := root129_rdn_cert (-182076694916 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (304262422513761509153286651904000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-182076694909 : Int)-1) * 304262422513761509153286651904000 < (-50385184546581078545092068597627 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10147411928255982936062267752447 rfl
  have hInt84 : (-50385184546581078545092068597627 : Int) * 1099511627776 ≤ (-182076694909 : Int) * 304262422513761509153286651904000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 294115010585505526217224384151552 rfl
  have hBridge85 : (rup ((q11EdgeS004G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P08AtanValue.hi))) = N3.frac (-182076694909) 1099511627776 := root129_rup_cert (-182076694909 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G011082P08.g.lo = N3.frac (-45519173729) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-182076694916 : Int) * 274877906944 = (-45519173729 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P08AtanValue.lo))) = q11EdgeS004G011082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G011082P08.g.hi = N3.frac (-182076694909) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-182076694909 : Int) * 1099511627776 = (-182076694909 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P08AtanValue.hi))) = q11EdgeS004G011082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G011082P08.l.lo = N3.frac (137737010711) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (137737010711 : Int) * 1099511627776 = (137737010711 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P08LogValue.lo) = q11EdgeS004G011082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G011082P08.l.hi = N3.frac (34434252679) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (34434252679 : Int) * 274877906944 = (34434252679 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P08LogValue.hi) = q11EdgeS004G011082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G011082P08.a.lo = N3.frac (1023995375479) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1023995375479 : Int) * 1099511627776 = (1023995375479 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G011082P08AtanValue.lo = q11EdgeS004G011082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G011082P08.a.hi = N3.frac (1023995375481) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1023995375481 : Int) * 1099511627776 = (1023995375481 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G011082P08AtanValue.hi = q11EdgeS004G011082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G011082P08_exact : edge (q11EdgeS004G011082X - pinnedEdge 8) q11EdgeS004G011082Y = q11EdgeS004G011082P08 := by
  rw [q11EdgeS004G011082P08U_exact]
  exact q11EdgeS004G011082P08AtU_exact

end Li2Lean.P0.Q11Data
end
