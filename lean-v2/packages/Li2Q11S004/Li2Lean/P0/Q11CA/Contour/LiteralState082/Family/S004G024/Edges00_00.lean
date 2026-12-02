/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G024.Coordinates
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
def q11EdgeS004G024082P00U : Rat := ((10426631674456383134199 : Rat) / 5887976825446319005000)
def q11EdgeS004G024082P00LogArgument : Rat := ((131997844426392327431848157603433302443371601 : Rat) / 34668271096992912541193318904224190025000000)
def q11EdgeS004G024082P00AtanArgument : Rat := ((10426631674456383134199 : Rat) / 4825266453950000000000)
theorem q11EdgeS004G024082P00U_exact : q11EdgeS004G024082X - pinnedEdge 0 = q11EdgeS004G024082P00U := by
  have hBridge1 : q11EdgeS004G024082X = N3.frac (11898625880817962885449) (5887976825446319005000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11898625880817962885449 : Int) * 32 - (8 : Int) * 5887976825446319005000) * (5887976825446319005000 : Int) = (10426631674456383134199 : Int) * 5887976825446319005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G024082X - pinnedEdge 0) = N3.frac (10426631674456383134199) (5887976825446319005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G024082P00U = N3.frac (10426631674456383134199) (5887976825446319005000) := rfl
  have hInt9 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10426631674456383134199 : Int) * 5887976825446319005000 = (10426631674456383134199 : Int) * 5887976825446319005000 := rfl
  have hBridge12 : (q11EdgeS004G024082X - pinnedEdge 0) = q11EdgeS004G024082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G024082P00LogArgument_exact : q11EdgeS004G024082P00U ^ 2 + q11EdgeS004G024082Y ^ 2 = q11EdgeS004G024082P00LogArgument := by
  have hBridge1 : q11EdgeS004G024082P00U = N3.frac (10426631674456383134199) (5887976825446319005000) := rfl
  have hInt2 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10426631674456383134199 : Int) * (10426631674456383134199 : Int) * (34668271096992912541193318904224190025000000 : Int) = (108714648074777119961245657603433302443371601 : Int) * 5887976825446319005000 * 5887976825446319005000 := rfl
  have hBridge6 : (q11EdgeS004G024082P00U * q11EdgeS004G024082P00U) = N3.frac (108714648074777119961245657603433302443371601) (34668271096992912541193318904224190025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P00U ^ 2) = (q11EdgeS004G024082P00U * q11EdgeS004G024082P00U) := pow_two q11EdgeS004G024082P00U
  have hBridge8 : (q11EdgeS004G024082P00U ^ 2) = N3.frac (108714648074777119961245657603433302443371601) (34668271096992912541193318904224190025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
  have hInt10 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1386730843879716501647732756168967601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (965053290790000000 : Int) * (965053290790000000 : Int) * (1386730843879716501647732756168967601 : Int) = (931327854064608298824100000000000000 : Int) * 1177595365089263801 * 1177595365089263801 := rfl
  have hBridge14 : (q11EdgeS004G024082Y * q11EdgeS004G024082Y) = N3.frac (931327854064608298824100000000000000) (1386730843879716501647732756168967601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G024082Y ^ 2) = (q11EdgeS004G024082Y * q11EdgeS004G024082Y) := pow_two q11EdgeS004G024082Y
  have hBridge16 : (q11EdgeS004G024082Y ^ 2) = N3.frac (931327854064608298824100000000000000) (1386730843879716501647732756168967601) := hBridge15.trans hBridge14
  have hInt17 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1386730843879716501647732756168967601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((108714648074777119961245657603433302443371601 : Int) * 1386730843879716501647732756168967601 + (931327854064608298824100000000000000 : Int) * 34668271096992912541193318904224190025000000) * (34668271096992912541193318904224190025000000 : Int) = (131997844426392327431848157603433302443371601 : Int) * 34668271096992912541193318904224190025000000 * 1386730843879716501647732756168967601 := rfl
  have hBridge21 : ((q11EdgeS004G024082P00U ^ 2) + (q11EdgeS004G024082Y ^ 2)) = N3.frac (131997844426392327431848157603433302443371601) (34668271096992912541193318904224190025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G024082P00LogArgument = N3.frac (131997844426392327431848157603433302443371601) (34668271096992912541193318904224190025000000) := rfl
  have hInt23 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131997844426392327431848157603433302443371601 : Int) * 34668271096992912541193318904224190025000000 = (131997844426392327431848157603433302443371601 : Int) * 34668271096992912541193318904224190025000000 := rfl
  have hBridge26 : ((q11EdgeS004G024082P00U ^ 2) + (q11EdgeS004G024082Y ^ 2)) = q11EdgeS004G024082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G024082P00AtanArgument_exact : q11EdgeS004G024082P00U / q11EdgeS004G024082Y = q11EdgeS004G024082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G024082P00U = N3.frac (10426631674456383134199) (5887976825446319005000) := rfl
  have hBridge2 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (965053290790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10426631674456383134199 : Int) * 1177595365089263801 * (4825266453950000000000 : Int) = (10426631674456383134199 : Int) * 5887976825446319005000 * (965053290790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G024082P00U / q11EdgeS004G024082Y) = N3.frac (10426631674456383134199) (4825266453950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G024082P00AtanArgument = N3.frac (10426631674456383134199) (4825266453950000000000) := rfl
  have hInt10 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10426631674456383134199 : Int) * 4825266453950000000000 = (10426631674456383134199 : Int) * 4825266453950000000000 := rfl
  have hBridge13 : (q11EdgeS004G024082P00U / q11EdgeS004G024082Y) = q11EdgeS004G024082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G024082P00LogK : Int := 2
def q11EdgeS004G024082P00LogDown : Rat := ((523292481121 : Rat) / 549755813888)
def q11EdgeS004G024082P00LogUp : Rat := ((1046584962243 : Rat) / 1099511627776)
def q11EdgeS004G024082P00LogY : Rat := ((-26463332767 : Rat) / 1073048295009)
theorem q11EdgeS004G024082P00LogK_exact : logRed q11EdgeS004G024082P00LogArgument = q11EdgeS004G024082P00LogK := by
  have hBridge1 : q11EdgeS004G024082P00LogArgument = N3.frac (131997844426392327431848157603433302443371601) (34668271096992912541193318904224190025000000) := rfl
  have hInt2 : (34668271096992912541193318904224190025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10779087732331640215761405396198143447188401 : Int) * 131997844426392327431848157603433302443371601 + (-41040879759191666816849973786128880143688092 : Int) * 34668271096992912541193318904224190025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G024082P00LogArgument.num = (131997844426392327431848157603433302443371601 : Int) ∧ q11EdgeS004G024082P00LogArgument.den = (34668271096992912541193318904224190025000000 : Nat) := N3.canonical hInt2 (10779087732331640215761405396198143447188401) (-41040879759191666816849973786128880143688092) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 131997844426392327431848157603433302443371601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (131997844426392327431848157603433302443371601 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 131997844426392327431848157603433302443371601 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 34668271096992912541193318904224190025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (34668271096992912541193318904224190025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 34668271096992912541193318904224190025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (138673084387971650164773275616896760100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131997844426392327431848157603433302443371601 : Int) * 1 * (138673084387971650164773275616896760100000000 : Int) = (131997844426392327431848157603433302443371601 : Int) * 34668271096992912541193318904224190025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G024082P00LogArgument / pow2z (2 : Int)) = N3.frac (131997844426392327431848157603433302443371601) (138673084387971650164773275616896760100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (138673084387971650164773275616896760100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138673084387971650164773275616896760099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (131997844426392327431848157603433302443371601 : Int) * 3 ≤ (4 : Int) * 138673084387971650164773275616896760100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 158698804272709618363548629657287133069885197 rfl
  have hBridge42 : (q11EdgeS004G024082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (138673084387971650164773275616896760100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138673084387971650164773275616896760099999999 rfl
  have hInt45 : (2 : Int) * 138673084387971650164773275616896760100000000 ≤ (131997844426392327431848157603433302443371601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118647364503233681965997921576506387130114803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G024082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G024082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G024082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 131997844426392327431848157603433302443371601 : Int) - (Nat.log2 34668271096992912541193318904224190025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G024082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G024082P00LogDown_exact : rdn (q11EdgeS004G024082P00LogArgument / pow2z q11EdgeS004G024082P00LogK) = q11EdgeS004G024082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G024082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G024082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G024082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P00LogArgument = N3.frac (131997844426392327431848157603433302443371601) (34668271096992912541193318904224190025000000) := rfl
  have hInt10 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (138673084387971650164773275616896760100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131997844426392327431848157603433302443371601 : Int) * 1 * (138673084387971650164773275616896760100000000 : Int) = (131997844426392327431848157603433302443371601 : Int) * 34668271096992912541193318904224190025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P00LogArgument / pow2z q11EdgeS004G024082P00LogK) = N3.frac (131997844426392327431848157603433302443371601) (138673084387971650164773275616896760100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (138673084387971650164773275616896760100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1046584962242 : Int) * 138673084387971650164773275616896760100000000 ≤ (131997844426392327431848157603433302443371601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18847783122873730616986529288194932961189376 rfl
  have hInt18 : (131997844426392327431848157603433302443371601 : Int) * 1099511627776 < ((1046584962242 : Int)+1) * 138673084387971650164773275616896760100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119825301265097919547786746328701827138810623 rfl
  have hBridge19 : (rdn (q11EdgeS004G024082P00LogArgument / pow2z q11EdgeS004G024082P00LogK)) = N3.frac (1046584962242) 1099511627776 := root129_rdn_cert (1046584962242 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G024082P00LogDown = N3.frac (523292481121) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046584962242 : Int) * 549755813888 = (523292481121 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G024082P00LogArgument / pow2z q11EdgeS004G024082P00LogK)) = q11EdgeS004G024082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G024082P00LogUp_exact : rup (q11EdgeS004G024082P00LogArgument / pow2z q11EdgeS004G024082P00LogK) = q11EdgeS004G024082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G024082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G024082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G024082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P00LogArgument = N3.frac (131997844426392327431848157603433302443371601) (34668271096992912541193318904224190025000000) := rfl
  have hInt10 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (138673084387971650164773275616896760100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131997844426392327431848157603433302443371601 : Int) * 1 * (138673084387971650164773275616896760100000000 : Int) = (131997844426392327431848157603433302443371601 : Int) * 34668271096992912541193318904224190025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P00LogArgument / pow2z q11EdgeS004G024082P00LogK) = N3.frac (131997844426392327431848157603433302443371601) (138673084387971650164773275616896760100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (138673084387971650164773275616896760100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1046584962243 : Int)-1) * 138673084387971650164773275616896760100000000 < (131997844426392327431848157603433302443371601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18847783122873730616986529288194932961189375 rfl
  have hInt18 : (131997844426392327431848157603433302443371601 : Int) * 1099511627776 ≤ (1046584962243 : Int) * 138673084387971650164773275616896760100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119825301265097919547786746328701827138810624 rfl
  have hBridge19 : (rup (q11EdgeS004G024082P00LogArgument / pow2z q11EdgeS004G024082P00LogK)) = N3.frac (1046584962243) 1099511627776 := root129_rup_cert (1046584962243 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G024082P00LogUp = N3.frac (1046584962243) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046584962243 : Int) * 1099511627776 = (1046584962243 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G024082P00LogArgument / pow2z q11EdgeS004G024082P00LogK)) = q11EdgeS004G024082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G024082P00LogY_exact : logCoordinate q11EdgeS004G024082P00LogDown = q11EdgeS004G024082P00LogY := by
  have hBridge1 : q11EdgeS004G024082P00LogDown = N3.frac (523292481121) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((523292481121 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-26463332767 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G024082P00LogDown - (1 : Rat)) = N3.frac (-26463332767) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((523292481121 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1073048295009 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G024082P00LogDown + (1 : Rat)) = N3.frac (1073048295009) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-26463332767 : Int) * 549755813888 * (1073048295009 : Int) = (-26463332767 : Int) * 549755813888 * (1073048295009 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G024082P00LogDown - (1 : Rat)) / (q11EdgeS004G024082P00LogDown + (1 : Rat))) = N3.frac (-26463332767) (1073048295009) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G024082P00LogDown = ((q11EdgeS004G024082P00LogDown - (1 : Rat)) / (q11EdgeS004G024082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G024082P00LogDown = N3.frac (-26463332767) (1073048295009) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G024082P00LogY = N3.frac (-26463332767) (1073048295009) := rfl
  have hInt23 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-26463332767 : Int) * 1073048295009 = (-26463332767 : Int) * 1073048295009 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G024082P00LogDown = q11EdgeS004G024082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G024082P00LogH0 : Rat := ((259788685886254911946987720529373533150670666253442475180825260253336247921320058873531290573729173317469976690241661299204 : Rat) / 259736009015164973557745190863163894116212051889528606172642056665171076226950022066350000880940465815793985686429372914795)
def q11EdgeS004G024082P00LogH1 : Rat := ((75219578398086429315393797680286483361156421541499452478976138475352067211203251083964874924645081 : Rat) / 225576381301215615027325056739079500207692131867636113603410680438641242751599060914879376222129195)
def q11EdgeS004G024082P00LogH2 : Rat := ((39198893087946977938503704528756559910001108537299985003388956070953587744 : Rat) / 195909315746745219969949976224392197117503839017689979791728602877213551595)
def q11EdgeS004G024082P00LogH3 : Rat := ((4863556908286325717810029791893791847690363970365 : Rat) / 34028793063319776771554525812808660985956441148399)
def q11EdgeS004G024082P00LogH4 : Rat := ((469335624054413837788796 : Rat) / 4221919692546313612470297)
def q11EdgeS004G024082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G024082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G024082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G024082P00LogP1 : Rat := ((700307981136975876289 : Rat) / 1151432643421721894310081)
def q11EdgeS004G024082P00LogP2 : Rat := ((490431268444146959758073115703139432411521 : Rat) / 1325797132337134159930695810888649129322978226561)
def q11EdgeS004G024082P00LogP3 : Rat := ((343452931490566821410127255574402255739168242792019177434325569 : Rat) / 1526566096727884830934675139410848289227302641696285556818664438004261441)
def q11EdgeS004G024082P00LogP4 : Rat := ((240522829067734937502260064604342186489848983746247602538750434127825908561493533441 : Rat) / 1757738036113368428784351091473346754865133495072489196909693613807594099363109565570488645886721)
def q11EdgeS004G024082P00LogP5 : Rat := ((168440056841779391604431282780749161720981141871093796411921174160241979737928276012270856806687900480449 : Rat) / 2023916953364921871878533954777900473632821183554768359786821220767566827742467704413116889981354279084108979374774334401)
def q11EdgeS004G024082P00LogP6 : Rat := ((117959916149463986569979324288464775726640261889453826051494463649743098138304388975851043131643570010505084607512125887173761 : Rat) / 2330404047679009825924950444302149436652205331242271634618691865635303770379183039558491058551314919823625271044192239684925616402688475879396481)
theorem q11EdgeS004G024082P00LogH6_exact : hsum (q11EdgeS004G024082P00LogY ^ 2) 6 0 = q11EdgeS004G024082P00LogH6 := by
  have hBridge1 : q11EdgeS004G024082P00LogY = N3.frac (-26463332767) (1073048295009) := rfl
  have hInt2 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26463332767 : Int) * (-26463332767 : Int) * (1151432643421721894310081 : Int) = (700307981136975876289 : Int) * 1073048295009 * 1073048295009 := rfl
  have hBridge6 : (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogY) = N3.frac (700307981136975876289) (1151432643421721894310081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P00LogY ^ 2) = (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogY) := pow_two q11EdgeS004G024082P00LogY
  have hBridge8 : (q11EdgeS004G024082P00LogY ^ 2) = N3.frac (700307981136975876289) (1151432643421721894310081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G024082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G024082P00LogH5_exact : hsum (q11EdgeS004G024082P00LogY ^ 2) 5 1 = q11EdgeS004G024082P00LogH5 := by
  have hBridge1 : q11EdgeS004G024082P00LogY = N3.frac (-26463332767) (1073048295009) := rfl
  have hInt2 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26463332767 : Int) * (-26463332767 : Int) * (1151432643421721894310081 : Int) = (700307981136975876289 : Int) * 1073048295009 * 1073048295009 := rfl
  have hBridge6 : (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogY) = N3.frac (700307981136975876289) (1151432643421721894310081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P00LogY ^ 2) = (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogY) := pow_two q11EdgeS004G024082P00LogY
  have hBridge8 : (q11EdgeS004G024082P00LogY ^ 2) = N3.frac (700307981136975876289) (1151432643421721894310081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (700307981136975876289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1151432643421721894310081 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G024082P00LogY ^ 2) * q11EdgeS004G024082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G024082P00LogY ^ 2) * q11EdgeS004G024082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G024082P00LogY ^ 2) * q11EdgeS004G024082P00LogH6)) = q11EdgeS004G024082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P00LogY ^ 2) 5 0 q11EdgeS004G024082P00LogH6 q11EdgeS004G024082P00LogH5 q11EdgeS004G024082P00LogH6_exact hBridge32
theorem q11EdgeS004G024082P00LogH4_exact : hsum (q11EdgeS004G024082P00LogY ^ 2) 4 2 = q11EdgeS004G024082P00LogH4 := by
  have hBridge1 : q11EdgeS004G024082P00LogY = N3.frac (-26463332767) (1073048295009) := rfl
  have hInt2 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26463332767 : Int) * (-26463332767 : Int) * (1151432643421721894310081 : Int) = (700307981136975876289 : Int) * 1073048295009 * 1073048295009 := rfl
  have hBridge6 : (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogY) = N3.frac (700307981136975876289) (1151432643421721894310081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P00LogY ^ 2) = (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogY) := pow_two q11EdgeS004G024082P00LogY
  have hBridge8 : (q11EdgeS004G024082P00LogY ^ 2) = N3.frac (700307981136975876289) (1151432643421721894310081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P00LogH4 = N3.frac (469335624054413837788796) (4221919692546313612470297) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12665759077638940837410891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (700307981136975876289 : Int) * (1 : Int) * (12665759077638940837410891 : Int) = (700307981136975876289 : Int) * 1151432643421721894310081 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G024082P00LogY ^ 2) * q11EdgeS004G024082P00LogH5) = N3.frac (700307981136975876289) (12665759077638940837410891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12665759077638940837410891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4221919692546313612470297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12665759077638940837410891 + (700307981136975876289 : Int) * 9) * (4221919692546313612470297 : Int) = (469335624054413837788796 : Int) * 9 * 12665759077638940837410891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G024082P00LogY ^ 2) * q11EdgeS004G024082P00LogH5)) = N3.frac (469335624054413837788796) (4221919692546313612470297) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4221919692546313612470297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4221919692546313612470297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (469335624054413837788796 : Int) * 4221919692546313612470297 = (469335624054413837788796 : Int) * 4221919692546313612470297 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G024082P00LogY ^ 2) * q11EdgeS004G024082P00LogH5)) = q11EdgeS004G024082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P00LogY ^ 2) 4 1 q11EdgeS004G024082P00LogH5 q11EdgeS004G024082P00LogH4 q11EdgeS004G024082P00LogH5_exact hBridge32
theorem q11EdgeS004G024082P00LogH3_exact : hsum (q11EdgeS004G024082P00LogY ^ 2) 3 3 = q11EdgeS004G024082P00LogH3 := by
  have hBridge1 : q11EdgeS004G024082P00LogY = N3.frac (-26463332767) (1073048295009) := rfl
  have hInt2 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26463332767 : Int) * (-26463332767 : Int) * (1151432643421721894310081 : Int) = (700307981136975876289 : Int) * 1073048295009 * 1073048295009 := rfl
  have hBridge6 : (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogY) = N3.frac (700307981136975876289) (1151432643421721894310081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P00LogY ^ 2) = (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogY) := pow_two q11EdgeS004G024082P00LogY
  have hBridge8 : (q11EdgeS004G024082P00LogY ^ 2) = N3.frac (700307981136975876289) (1151432643421721894310081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P00LogH3 = N3.frac (4863556908286325717810029791893791847690363970365) (34028793063319776771554525812808660985956441148399) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P00LogH4 = N3.frac (469335624054413837788796) (4221919692546313612470297) := rfl
  have hInt19 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4221919692546313612470297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4861256151902825253079217973258380140850920164057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (700307981136975876289 : Int) * (469335624054413837788796 : Int) * (4861256151902825253079217973258380140850920164057 : Int) = (328679483357209247258831233630243834206258044 : Int) * 1151432643421721894310081 * 4221919692546313612470297 := rfl
  have hBridge23 : ((q11EdgeS004G024082P00LogY ^ 2) * q11EdgeS004G024082P00LogH4) = N3.frac (328679483357209247258831233630243834206258044) (4861256151902825253079217973258380140850920164057) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4861256151902825253079217973258380140850920164057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34028793063319776771554525812808660985956441148399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4861256151902825253079217973258380140850920164057 + (328679483357209247258831233630243834206258044 : Int) * 7) * (34028793063319776771554525812808660985956441148399 : Int) = (4863556908286325717810029791893791847690363970365 : Int) * 7 * 4861256151902825253079217973258380140850920164057 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G024082P00LogY ^ 2) * q11EdgeS004G024082P00LogH4)) = N3.frac (4863556908286325717810029791893791847690363970365) (34028793063319776771554525812808660985956441148399) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34028793063319776771554525812808660985956441148399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34028793063319776771554525812808660985956441148399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4863556908286325717810029791893791847690363970365 : Int) * 34028793063319776771554525812808660985956441148399 = (4863556908286325717810029791893791847690363970365 : Int) * 34028793063319776771554525812808660985956441148399 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G024082P00LogY ^ 2) * q11EdgeS004G024082P00LogH4)) = q11EdgeS004G024082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P00LogY ^ 2) 3 2 q11EdgeS004G024082P00LogH4 q11EdgeS004G024082P00LogH3 q11EdgeS004G024082P00LogH4_exact hBridge32
theorem q11EdgeS004G024082P00LogH2_exact : hsum (q11EdgeS004G024082P00LogY ^ 2) 2 4 = q11EdgeS004G024082P00LogH2 := by
  have hBridge1 : q11EdgeS004G024082P00LogY = N3.frac (-26463332767) (1073048295009) := rfl
  have hInt2 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26463332767 : Int) * (-26463332767 : Int) * (1151432643421721894310081 : Int) = (700307981136975876289 : Int) * 1073048295009 * 1073048295009 := rfl
  have hBridge6 : (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogY) = N3.frac (700307981136975876289) (1151432643421721894310081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P00LogY ^ 2) = (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogY) := pow_two q11EdgeS004G024082P00LogY
  have hBridge8 : (q11EdgeS004G024082P00LogY ^ 2) = N3.frac (700307981136975876289) (1151432643421721894310081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P00LogH2 = N3.frac (39198893087946977938503704528756559910001108537299985003388956070953587744) (195909315746745219969949976224392197117503839017689979791728602877213551595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P00LogH3 = N3.frac (4863556908286325717810029791893791847690363970365) (34028793063319776771554525812808660985956441148399) := rfl
  have hInt19 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34028793063319776771554525812808660985956441148399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39181863149349043993989995244878439423500767803537995958345720575442710319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (700307981136975876289 : Int) * (4863556908286325717810029791893791847690363970365 : Int) * (39181863149349043993989995244878439423500767803537995958345720575442710319 : Int) = (3405987719586788902741856775624097300068146752397809008647099102175485 : Int) * 1151432643421721894310081 * 34028793063319776771554525812808660985956441148399 := rfl
  have hBridge23 : ((q11EdgeS004G024082P00LogY ^ 2) * q11EdgeS004G024082P00LogH3) = N3.frac (3405987719586788902741856775624097300068146752397809008647099102175485) (39181863149349043993989995244878439423500767803537995958345720575442710319) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39181863149349043993989995244878439423500767803537995958345720575442710319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (195909315746745219969949976224392197117503839017689979791728602877213551595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39181863149349043993989995244878439423500767803537995958345720575442710319 + (3405987719586788902741856775624097300068146752397809008647099102175485 : Int) * 5) * (195909315746745219969949976224392197117503839017689979791728602877213551595 : Int) = (39198893087946977938503704528756559910001108537299985003388956070953587744 : Int) * 5 * 39181863149349043993989995244878439423500767803537995958345720575442710319 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G024082P00LogY ^ 2) * q11EdgeS004G024082P00LogH3)) = N3.frac (39198893087946977938503704528756559910001108537299985003388956070953587744) (195909315746745219969949976224392197117503839017689979791728602877213551595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (195909315746745219969949976224392197117503839017689979791728602877213551595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (195909315746745219969949976224392197117503839017689979791728602877213551595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39198893087946977938503704528756559910001108537299985003388956070953587744 : Int) * 195909315746745219969949976224392197117503839017689979791728602877213551595 = (39198893087946977938503704528756559910001108537299985003388956070953587744 : Int) * 195909315746745219969949976224392197117503839017689979791728602877213551595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G024082P00LogY ^ 2) * q11EdgeS004G024082P00LogH3)) = q11EdgeS004G024082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P00LogY ^ 2) 2 3 q11EdgeS004G024082P00LogH3 q11EdgeS004G024082P00LogH2 q11EdgeS004G024082P00LogH3_exact hBridge32
theorem q11EdgeS004G024082P00LogH1_exact : hsum (q11EdgeS004G024082P00LogY ^ 2) 1 5 = q11EdgeS004G024082P00LogH1 := by
  have hBridge1 : q11EdgeS004G024082P00LogY = N3.frac (-26463332767) (1073048295009) := rfl
  have hInt2 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26463332767 : Int) * (-26463332767 : Int) * (1151432643421721894310081 : Int) = (700307981136975876289 : Int) * 1073048295009 * 1073048295009 := rfl
  have hBridge6 : (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogY) = N3.frac (700307981136975876289) (1151432643421721894310081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P00LogY ^ 2) = (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogY) := pow_two q11EdgeS004G024082P00LogY
  have hBridge8 : (q11EdgeS004G024082P00LogY ^ 2) = N3.frac (700307981136975876289) (1151432643421721894310081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P00LogH1 = N3.frac (75219578398086429315393797680286483361156421541499452478976138475352067211203251083964874924645081) (225576381301215615027325056739079500207692131867636113603410680438641242751599060914879376222129195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P00LogH2 = N3.frac (39198893087946977938503704528756559910001108537299985003388956070953587744) (195909315746745219969949976224392197117503839017689979791728602877213551595) := rfl
  have hInt19 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (195909315746745219969949976224392197117503839017689979791728602877213551595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (225576381301215615027325056739079500207692131867636113603410680438641242751599060914879376222129195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (700307981136975876289 : Int) * (39198893087946977938503704528756559910001108537299985003388956070953587744 : Int) * (225576381301215615027325056739079500207692131867636113603410680438641242751599060914879376222129195 : Int) = (27451297681224306285445433926649958592377585620747944505911662471652960670230779005082850602016 : Int) * 1151432643421721894310081 * 195909315746745219969949976224392197117503839017689979791728602877213551595 := rfl
  have hBridge23 : ((q11EdgeS004G024082P00LogY ^ 2) * q11EdgeS004G024082P00LogH2) = N3.frac (27451297681224306285445433926649958592377585620747944505911662471652960670230779005082850602016) (225576381301215615027325056739079500207692131867636113603410680438641242751599060914879376222129195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (225576381301215615027325056739079500207692131867636113603410680438641242751599060914879376222129195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (225576381301215615027325056739079500207692131867636113603410680438641242751599060914879376222129195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 225576381301215615027325056739079500207692131867636113603410680438641242751599060914879376222129195 + (27451297681224306285445433926649958592377585620747944505911662471652960670230779005082850602016 : Int) * 3) * (225576381301215615027325056739079500207692131867636113603410680438641242751599060914879376222129195 : Int) = (75219578398086429315393797680286483361156421541499452478976138475352067211203251083964874924645081 : Int) * 3 * 225576381301215615027325056739079500207692131867636113603410680438641242751599060914879376222129195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G024082P00LogY ^ 2) * q11EdgeS004G024082P00LogH2)) = N3.frac (75219578398086429315393797680286483361156421541499452478976138475352067211203251083964874924645081) (225576381301215615027325056739079500207692131867636113603410680438641242751599060914879376222129195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (225576381301215615027325056739079500207692131867636113603410680438641242751599060914879376222129195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (225576381301215615027325056739079500207692131867636113603410680438641242751599060914879376222129195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (75219578398086429315393797680286483361156421541499452478976138475352067211203251083964874924645081 : Int) * 225576381301215615027325056739079500207692131867636113603410680438641242751599060914879376222129195 = (75219578398086429315393797680286483361156421541499452478976138475352067211203251083964874924645081 : Int) * 225576381301215615027325056739079500207692131867636113603410680438641242751599060914879376222129195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G024082P00LogY ^ 2) * q11EdgeS004G024082P00LogH2)) = q11EdgeS004G024082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P00LogY ^ 2) 1 4 q11EdgeS004G024082P00LogH2 q11EdgeS004G024082P00LogH1 q11EdgeS004G024082P00LogH2_exact hBridge32
theorem q11EdgeS004G024082P00LogH0_exact : hsum (q11EdgeS004G024082P00LogY ^ 2) 0 6 = q11EdgeS004G024082P00LogH0 := by
  have hBridge1 : q11EdgeS004G024082P00LogY = N3.frac (-26463332767) (1073048295009) := rfl
  have hInt2 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26463332767 : Int) * (-26463332767 : Int) * (1151432643421721894310081 : Int) = (700307981136975876289 : Int) * 1073048295009 * 1073048295009 := rfl
  have hBridge6 : (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogY) = N3.frac (700307981136975876289) (1151432643421721894310081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P00LogY ^ 2) = (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogY) := pow_two q11EdgeS004G024082P00LogY
  have hBridge8 : (q11EdgeS004G024082P00LogY ^ 2) = N3.frac (700307981136975876289) (1151432643421721894310081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P00LogH0 = N3.frac (259788685886254911946987720529373533150670666253442475180825260253336247921320058873531290573729173317469976690241661299204) (259736009015164973557745190863163894116212051889528606172642056665171076226950022066350000880940465815793985686429372914795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P00LogH1 = N3.frac (75219578398086429315393797680286483361156421541499452478976138475352067211203251083964874924645081) (225576381301215615027325056739079500207692131867636113603410680438641242751599060914879376222129195) := rfl
  have hInt19 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (225576381301215615027325056739079500207692131867636113603410680438641242751599060914879376222129195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259736009015164973557745190863163894116212051889528606172642056665171076226950022066350000880940465815793985686429372914795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (700307981136975876289 : Int) * (75219578398086429315393797680286483361156421541499452478976138475352067211203251083964874924645081 : Int) * (259736009015164973557745190863163894116212051889528606172642056665171076226950022066350000880940465815793985686429372914795 : Int) = (52676871089938389242529666209639034458614363913869008183203588165171694370036807181289692788707501675991003812288384409 : Int) * 1151432643421721894310081 * 225576381301215615027325056739079500207692131867636113603410680438641242751599060914879376222129195 := rfl
  have hBridge23 : ((q11EdgeS004G024082P00LogY ^ 2) * q11EdgeS004G024082P00LogH1) = N3.frac (52676871089938389242529666209639034458614363913869008183203588165171694370036807181289692788707501675991003812288384409) (259736009015164973557745190863163894116212051889528606172642056665171076226950022066350000880940465815793985686429372914795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (259736009015164973557745190863163894116212051889528606172642056665171076226950022066350000880940465815793985686429372914795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (259736009015164973557745190863163894116212051889528606172642056665171076226950022066350000880940465815793985686429372914795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 259736009015164973557745190863163894116212051889528606172642056665171076226950022066350000880940465815793985686429372914795 + (52676871089938389242529666209639034458614363913869008183203588165171694370036807181289692788707501675991003812288384409 : Int) * 1) * (259736009015164973557745190863163894116212051889528606172642056665171076226950022066350000880940465815793985686429372914795 : Int) = (259788685886254911946987720529373533150670666253442475180825260253336247921320058873531290573729173317469976690241661299204 : Int) * 1 * 259736009015164973557745190863163894116212051889528606172642056665171076226950022066350000880940465815793985686429372914795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G024082P00LogY ^ 2) * q11EdgeS004G024082P00LogH1)) = N3.frac (259788685886254911946987720529373533150670666253442475180825260253336247921320058873531290573729173317469976690241661299204) (259736009015164973557745190863163894116212051889528606172642056665171076226950022066350000880940465815793985686429372914795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (259736009015164973557745190863163894116212051889528606172642056665171076226950022066350000880940465815793985686429372914795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (259736009015164973557745190863163894116212051889528606172642056665171076226950022066350000880940465815793985686429372914795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (259788685886254911946987720529373533150670666253442475180825260253336247921320058873531290573729173317469976690241661299204 : Int) * 259736009015164973557745190863163894116212051889528606172642056665171076226950022066350000880940465815793985686429372914795 = (259788685886254911946987720529373533150670666253442475180825260253336247921320058873531290573729173317469976690241661299204 : Int) * 259736009015164973557745190863163894116212051889528606172642056665171076226950022066350000880940465815793985686429372914795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G024082P00LogY ^ 2) * q11EdgeS004G024082P00LogH1)) = q11EdgeS004G024082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P00LogY ^ 2) 0 5 q11EdgeS004G024082P00LogH1 q11EdgeS004G024082P00LogH0 q11EdgeS004G024082P00LogH1_exact hBridge32
theorem q11EdgeS004G024082P00LogP0_exact : (q11EdgeS004G024082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G024082P00LogP0 := by
  have hBridge1 : q11EdgeS004G024082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G024082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G024082P00LogP1_exact : (q11EdgeS004G024082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G024082P00LogP1 := by
  have hBridge1 : q11EdgeS004G024082P00LogP1 = N3.frac (700307981136975876289) (1151432643421721894310081) := rfl
  have hBridge2 : q11EdgeS004G024082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G024082P00LogY = N3.frac (-26463332767) (1073048295009) := rfl
  have hInt4 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26463332767 : Int) * (-26463332767 : Int) * (1151432643421721894310081 : Int) = (700307981136975876289 : Int) * 1073048295009 * 1073048295009 := rfl
  have hBridge8 : (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogY) = N3.frac (700307981136975876289) (1151432643421721894310081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P00LogY ^ 2) = (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogY) := pow_two q11EdgeS004G024082P00LogY
  have hBridge10 : (q11EdgeS004G024082P00LogY ^ 2) = N3.frac (700307981136975876289) (1151432643421721894310081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (700307981136975876289 : Int) * (1151432643421721894310081 : Int) = (700307981136975876289 : Int) * 1 * 1151432643421721894310081 := rfl
  have hBridge15 : (q11EdgeS004G024082P00LogP0 * (q11EdgeS004G024082P00LogY ^ 2)) = N3.frac (700307981136975876289) (1151432643421721894310081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (700307981136975876289 : Int) * 1151432643421721894310081 = (700307981136975876289 : Int) * 1151432643421721894310081 := rfl
  have hBridge19 : (q11EdgeS004G024082P00LogP0 * (q11EdgeS004G024082P00LogY ^ 2)) = q11EdgeS004G024082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P00LogY ^ 2) 0 q11EdgeS004G024082P00LogP0 q11EdgeS004G024082P00LogP1 q11EdgeS004G024082P00LogP0_exact hBridge19
theorem q11EdgeS004G024082P00LogP2_exact : (q11EdgeS004G024082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G024082P00LogP2 := by
  have hBridge1 : q11EdgeS004G024082P00LogP2 = N3.frac (490431268444146959758073115703139432411521) (1325797132337134159930695810888649129322978226561) := rfl
  have hBridge2 : q11EdgeS004G024082P00LogP1 = N3.frac (700307981136975876289) (1151432643421721894310081) := rfl
  have hBridge3 : q11EdgeS004G024082P00LogY = N3.frac (-26463332767) (1073048295009) := rfl
  have hInt4 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26463332767 : Int) * (-26463332767 : Int) * (1151432643421721894310081 : Int) = (700307981136975876289 : Int) * 1073048295009 * 1073048295009 := rfl
  have hBridge8 : (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogY) = N3.frac (700307981136975876289) (1151432643421721894310081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P00LogY ^ 2) = (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogY) := pow_two q11EdgeS004G024082P00LogY
  have hBridge10 : (q11EdgeS004G024082P00LogY ^ 2) = N3.frac (700307981136975876289) (1151432643421721894310081) := hBridge9.trans hBridge8
  have hInt11 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1325797132337134159930695810888649129322978226561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (700307981136975876289 : Int) * (700307981136975876289 : Int) * (1325797132337134159930695810888649129322978226561 : Int) = (490431268444146959758073115703139432411521 : Int) * 1151432643421721894310081 * 1151432643421721894310081 := rfl
  have hBridge15 : (q11EdgeS004G024082P00LogP1 * (q11EdgeS004G024082P00LogY ^ 2)) = N3.frac (490431268444146959758073115703139432411521) (1325797132337134159930695810888649129322978226561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1325797132337134159930695810888649129322978226561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1325797132337134159930695810888649129322978226561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (490431268444146959758073115703139432411521 : Int) * 1325797132337134159930695810888649129322978226561 = (490431268444146959758073115703139432411521 : Int) * 1325797132337134159930695810888649129322978226561 := rfl
  have hBridge19 : (q11EdgeS004G024082P00LogP1 * (q11EdgeS004G024082P00LogY ^ 2)) = q11EdgeS004G024082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P00LogY ^ 2) 1 q11EdgeS004G024082P00LogP1 q11EdgeS004G024082P00LogP2 q11EdgeS004G024082P00LogP1_exact hBridge19
theorem q11EdgeS004G024082P00LogP3_exact : (q11EdgeS004G024082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G024082P00LogP3 := by
  have hBridge1 : q11EdgeS004G024082P00LogP3 = N3.frac (343452931490566821410127255574402255739168242792019177434325569) (1526566096727884830934675139410848289227302641696285556818664438004261441) := rfl
  have hBridge2 : q11EdgeS004G024082P00LogP2 = N3.frac (490431268444146959758073115703139432411521) (1325797132337134159930695810888649129322978226561) := rfl
  have hBridge3 : q11EdgeS004G024082P00LogY = N3.frac (-26463332767) (1073048295009) := rfl
  have hInt4 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26463332767 : Int) * (-26463332767 : Int) * (1151432643421721894310081 : Int) = (700307981136975876289 : Int) * 1073048295009 * 1073048295009 := rfl
  have hBridge8 : (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogY) = N3.frac (700307981136975876289) (1151432643421721894310081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P00LogY ^ 2) = (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogY) := pow_two q11EdgeS004G024082P00LogY
  have hBridge10 : (q11EdgeS004G024082P00LogY ^ 2) = N3.frac (700307981136975876289) (1151432643421721894310081) := hBridge9.trans hBridge8
  have hInt11 : (1325797132337134159930695810888649129322978226561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1526566096727884830934675139410848289227302641696285556818664438004261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (490431268444146959758073115703139432411521 : Int) * (700307981136975876289 : Int) * (1526566096727884830934675139410848289227302641696285556818664438004261441 : Int) = (343452931490566821410127255574402255739168242792019177434325569 : Int) * 1325797132337134159930695810888649129322978226561 * 1151432643421721894310081 := rfl
  have hBridge15 : (q11EdgeS004G024082P00LogP2 * (q11EdgeS004G024082P00LogY ^ 2)) = N3.frac (343452931490566821410127255574402255739168242792019177434325569) (1526566096727884830934675139410848289227302641696285556818664438004261441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1526566096727884830934675139410848289227302641696285556818664438004261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1526566096727884830934675139410848289227302641696285556818664438004261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (343452931490566821410127255574402255739168242792019177434325569 : Int) * 1526566096727884830934675139410848289227302641696285556818664438004261441 = (343452931490566821410127255574402255739168242792019177434325569 : Int) * 1526566096727884830934675139410848289227302641696285556818664438004261441 := rfl
  have hBridge19 : (q11EdgeS004G024082P00LogP2 * (q11EdgeS004G024082P00LogY ^ 2)) = q11EdgeS004G024082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P00LogY ^ 2) 2 q11EdgeS004G024082P00LogP2 q11EdgeS004G024082P00LogP3 q11EdgeS004G024082P00LogP2_exact hBridge19
theorem q11EdgeS004G024082P00LogP4_exact : (q11EdgeS004G024082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G024082P00LogP4 := by
  have hBridge1 : q11EdgeS004G024082P00LogP4 = N3.frac (240522829067734937502260064604342186489848983746247602538750434127825908561493533441) (1757738036113368428784351091473346754865133495072489196909693613807594099363109565570488645886721) := rfl
  have hBridge2 : q11EdgeS004G024082P00LogP3 = N3.frac (343452931490566821410127255574402255739168242792019177434325569) (1526566096727884830934675139410848289227302641696285556818664438004261441) := rfl
  have hBridge3 : q11EdgeS004G024082P00LogY = N3.frac (-26463332767) (1073048295009) := rfl
  have hInt4 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26463332767 : Int) * (-26463332767 : Int) * (1151432643421721894310081 : Int) = (700307981136975876289 : Int) * 1073048295009 * 1073048295009 := rfl
  have hBridge8 : (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogY) = N3.frac (700307981136975876289) (1151432643421721894310081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P00LogY ^ 2) = (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogY) := pow_two q11EdgeS004G024082P00LogY
  have hBridge10 : (q11EdgeS004G024082P00LogY ^ 2) = N3.frac (700307981136975876289) (1151432643421721894310081) := hBridge9.trans hBridge8
  have hInt11 : (1526566096727884830934675139410848289227302641696285556818664438004261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1757738036113368428784351091473346754865133495072489196909693613807594099363109565570488645886721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (343452931490566821410127255574402255739168242792019177434325569 : Int) * (700307981136975876289 : Int) * (1757738036113368428784351091473346754865133495072489196909693613807594099363109565570488645886721 : Int) = (240522829067734937502260064604342186489848983746247602538750434127825908561493533441 : Int) * 1526566096727884830934675139410848289227302641696285556818664438004261441 * 1151432643421721894310081 := rfl
  have hBridge15 : (q11EdgeS004G024082P00LogP3 * (q11EdgeS004G024082P00LogY ^ 2)) = N3.frac (240522829067734937502260064604342186489848983746247602538750434127825908561493533441) (1757738036113368428784351091473346754865133495072489196909693613807594099363109565570488645886721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1757738036113368428784351091473346754865133495072489196909693613807594099363109565570488645886721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1757738036113368428784351091473346754865133495072489196909693613807594099363109565570488645886721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (240522829067734937502260064604342186489848983746247602538750434127825908561493533441 : Int) * 1757738036113368428784351091473346754865133495072489196909693613807594099363109565570488645886721 = (240522829067734937502260064604342186489848983746247602538750434127825908561493533441 : Int) * 1757738036113368428784351091473346754865133495072489196909693613807594099363109565570488645886721 := rfl
  have hBridge19 : (q11EdgeS004G024082P00LogP3 * (q11EdgeS004G024082P00LogY ^ 2)) = q11EdgeS004G024082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P00LogY ^ 2) 3 q11EdgeS004G024082P00LogP3 q11EdgeS004G024082P00LogP4 q11EdgeS004G024082P00LogP3_exact hBridge19
theorem q11EdgeS004G024082P00LogP5_exact : (q11EdgeS004G024082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G024082P00LogP5 := by
  have hBridge1 : q11EdgeS004G024082P00LogP5 = N3.frac (168440056841779391604431282780749161720981141871093796411921174160241979737928276012270856806687900480449) (2023916953364921871878533954777900473632821183554768359786821220767566827742467704413116889981354279084108979374774334401) := rfl
  have hBridge2 : q11EdgeS004G024082P00LogP4 = N3.frac (240522829067734937502260064604342186489848983746247602538750434127825908561493533441) (1757738036113368428784351091473346754865133495072489196909693613807594099363109565570488645886721) := rfl
  have hBridge3 : q11EdgeS004G024082P00LogY = N3.frac (-26463332767) (1073048295009) := rfl
  have hInt4 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26463332767 : Int) * (-26463332767 : Int) * (1151432643421721894310081 : Int) = (700307981136975876289 : Int) * 1073048295009 * 1073048295009 := rfl
  have hBridge8 : (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogY) = N3.frac (700307981136975876289) (1151432643421721894310081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P00LogY ^ 2) = (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogY) := pow_two q11EdgeS004G024082P00LogY
  have hBridge10 : (q11EdgeS004G024082P00LogY ^ 2) = N3.frac (700307981136975876289) (1151432643421721894310081) := hBridge9.trans hBridge8
  have hInt11 : (1757738036113368428784351091473346754865133495072489196909693613807594099363109565570488645886721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2023916953364921871878533954777900473632821183554768359786821220767566827742467704413116889981354279084108979374774334401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (240522829067734937502260064604342186489848983746247602538750434127825908561493533441 : Int) * (700307981136975876289 : Int) * (2023916953364921871878533954777900473632821183554768359786821220767566827742467704413116889981354279084108979374774334401 : Int) = (168440056841779391604431282780749161720981141871093796411921174160241979737928276012270856806687900480449 : Int) * 1757738036113368428784351091473346754865133495072489196909693613807594099363109565570488645886721 * 1151432643421721894310081 := rfl
  have hBridge15 : (q11EdgeS004G024082P00LogP4 * (q11EdgeS004G024082P00LogY ^ 2)) = N3.frac (168440056841779391604431282780749161720981141871093796411921174160241979737928276012270856806687900480449) (2023916953364921871878533954777900473632821183554768359786821220767566827742467704413116889981354279084108979374774334401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2023916953364921871878533954777900473632821183554768359786821220767566827742467704413116889981354279084108979374774334401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2023916953364921871878533954777900473632821183554768359786821220767566827742467704413116889981354279084108979374774334401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (168440056841779391604431282780749161720981141871093796411921174160241979737928276012270856806687900480449 : Int) * 2023916953364921871878533954777900473632821183554768359786821220767566827742467704413116889981354279084108979374774334401 = (168440056841779391604431282780749161720981141871093796411921174160241979737928276012270856806687900480449 : Int) * 2023916953364921871878533954777900473632821183554768359786821220767566827742467704413116889981354279084108979374774334401 := rfl
  have hBridge19 : (q11EdgeS004G024082P00LogP4 * (q11EdgeS004G024082P00LogY ^ 2)) = q11EdgeS004G024082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P00LogY ^ 2) 4 q11EdgeS004G024082P00LogP4 q11EdgeS004G024082P00LogP5 q11EdgeS004G024082P00LogP4_exact hBridge19
theorem q11EdgeS004G024082P00LogP6_exact : (q11EdgeS004G024082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G024082P00LogP6 := by
  have hBridge1 : q11EdgeS004G024082P00LogP6 = N3.frac (117959916149463986569979324288464775726640261889453826051494463649743098138304388975851043131643570010505084607512125887173761) (2330404047679009825924950444302149436652205331242271634618691865635303770379183039558491058551314919823625271044192239684925616402688475879396481) := rfl
  have hBridge2 : q11EdgeS004G024082P00LogP5 = N3.frac (168440056841779391604431282780749161720981141871093796411921174160241979737928276012270856806687900480449) (2023916953364921871878533954777900473632821183554768359786821220767566827742467704413116889981354279084108979374774334401) := rfl
  have hBridge3 : q11EdgeS004G024082P00LogY = N3.frac (-26463332767) (1073048295009) := rfl
  have hInt4 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26463332767 : Int) * (-26463332767 : Int) * (1151432643421721894310081 : Int) = (700307981136975876289 : Int) * 1073048295009 * 1073048295009 := rfl
  have hBridge8 : (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogY) = N3.frac (700307981136975876289) (1151432643421721894310081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P00LogY ^ 2) = (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogY) := pow_two q11EdgeS004G024082P00LogY
  have hBridge10 : (q11EdgeS004G024082P00LogY ^ 2) = N3.frac (700307981136975876289) (1151432643421721894310081) := hBridge9.trans hBridge8
  have hInt11 : (2023916953364921871878533954777900473632821183554768359786821220767566827742467704413116889981354279084108979374774334401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2330404047679009825924950444302149436652205331242271634618691865635303770379183039558491058551314919823625271044192239684925616402688475879396481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (168440056841779391604431282780749161720981141871093796411921174160241979737928276012270856806687900480449 : Int) * (700307981136975876289 : Int) * (2330404047679009825924950444302149436652205331242271634618691865635303770379183039558491058551314919823625271044192239684925616402688475879396481 : Int) = (117959916149463986569979324288464775726640261889453826051494463649743098138304388975851043131643570010505084607512125887173761 : Int) * 2023916953364921871878533954777900473632821183554768359786821220767566827742467704413116889981354279084108979374774334401 * 1151432643421721894310081 := rfl
  have hBridge15 : (q11EdgeS004G024082P00LogP5 * (q11EdgeS004G024082P00LogY ^ 2)) = N3.frac (117959916149463986569979324288464775726640261889453826051494463649743098138304388975851043131643570010505084607512125887173761) (2330404047679009825924950444302149436652205331242271634618691865635303770379183039558491058551314919823625271044192239684925616402688475879396481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2330404047679009825924950444302149436652205331242271634618691865635303770379183039558491058551314919823625271044192239684925616402688475879396481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2330404047679009825924950444302149436652205331242271634618691865635303770379183039558491058551314919823625271044192239684925616402688475879396481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (117959916149463986569979324288464775726640261889453826051494463649743098138304388975851043131643570010505084607512125887173761 : Int) * 2330404047679009825924950444302149436652205331242271634618691865635303770379183039558491058551314919823625271044192239684925616402688475879396481 = (117959916149463986569979324288464775726640261889453826051494463649743098138304388975851043131643570010505084607512125887173761 : Int) * 2330404047679009825924950444302149436652205331242271634618691865635303770379183039558491058551314919823625271044192239684925616402688475879396481 := rfl
  have hBridge19 : (q11EdgeS004G024082P00LogP5 * (q11EdgeS004G024082P00LogY ^ 2)) = q11EdgeS004G024082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P00LogY ^ 2) 5 q11EdgeS004G024082P00LogP5 q11EdgeS004G024082P00LogP6 q11EdgeS004G024082P00LogP5_exact hBridge19
def q11EdgeS004G024082P00LogPositive : QI := ⟨((735001918481 : Rat) / 549755813888), ((367500959241 : Rat) / 274877906944)⟩
theorem q11EdgeS004G024082P00LogPositive_exact : logPos q11EdgeS004G024082P00LogArgument q11EdgeS004G024082P00LogK = q11EdgeS004G024082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G024082P00LogArgument q11EdgeS004G024082P00LogK q11EdgeS004G024082P00LogDown q11EdgeS004G024082P00LogUp q11EdgeS004G024082P00LogY q11EdgeS004G024082P00LogH0 q11EdgeS004G024082P00LogP6 q11EdgeS004G024082P00LogPositive
    q11EdgeS004G024082P00LogDown_exact q11EdgeS004G024082P00LogUp_exact q11EdgeS004G024082P00LogY_exact q11EdgeS004G024082P00LogH0_exact q11EdgeS004G024082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P00LogDown = N3.frac (523292481121) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G024082P00LogUp = N3.frac (1046584962243) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G024082P00LogY = N3.frac (-26463332767) (1073048295009) := rfl
  have hBridge7 : q11EdgeS004G024082P00LogH0 = N3.frac (259788685886254911946987720529373533150670666253442475180825260253336247921320058873531290573729173317469976690241661299204) (259736009015164973557745190863163894116212051889528606172642056665171076226950022066350000880940465815793985686429372914795) := rfl
  have hBridge8 : q11EdgeS004G024082P00LogP6 = N3.frac (117959916149463986569979324288464775726640261889453826051494463649743098138304388975851043131643570010505084607512125887173761) (2330404047679009825924950444302149436652205331242271634618691865635303770379183039558491058551314919823625271044192239684925616402688475879396481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (523292481121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523292481120 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G024082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1073048295009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1073048295008 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-26463332767 : Int) * 1 < (0 : Int) * 1073048295009 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26463332766 rfl
  have hBridge16 : q11EdgeS004G024082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G024082P00LogY) = N3.frac (26463332767) (1073048295009) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-26463332767) (1073048295009))
  have hInt18 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (259736009015164973557745190863163894116212051889528606172642056665171076226950022066350000880940465815793985686429372914795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (278709281626165028100995045862187301604730349185556107674285792005408987738630293914551795517138814848071984604419589115317819380758155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-26463332767 : Int) * (259788685886254911946987720529373533150670666253442475180825260253336247921320058873531290573729173317469976690241661299204 : Int) * (278709281626165028100995045862187301604730349185556107674285792005408987738630293914551795517138814848071984604419589115317819380758155 : Int) = (-6874874443709600046241419911631609205808703790290445380002317359763415850685104751882289710839565461636025327685598364607741004217468 : Int) * 1073048295009 * 259736009015164973557745190863163894116212051889528606172642056665171076226950022066350000880940465815793985686429372914795 := rfl
  have hBridge22 : (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogH0) = N3.frac (-6874874443709600046241419911631609205808703790290445380002317359763415850685104751882289710839565461636025327685598364607741004217468) (278709281626165028100995045862187301604730349185556107674285792005408987738630293914551795517138814848071984604419589115317819380758155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (278709281626165028100995045862187301604730349185556107674285792005408987738630293914551795517138814848071984604419589115317819380758155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (278709281626165028100995045862187301604730349185556107674285792005408987738630293914551795517138814848071984604419589115317819380758155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6874874443709600046241419911631609205808703790290445380002317359763415850685104751882289710839565461636025327685598364607741004217468 : Int) * (278709281626165028100995045862187301604730349185556107674285792005408987738630293914551795517138814848071984604419589115317819380758155 : Int) = (-13749748887419200092482839823263218411617407580580890760004634719526831701370209503764579421679130923272050655371196729215482008434936 : Int) * 1 * 278709281626165028100995045862187301604730349185556107674285792005408987738630293914551795517138814848071984604419589115317819380758155 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogH0)) = N3.frac (-13749748887419200092482839823263218411617407580580890760004634719526831701370209503764579421679130923272050655371196729215482008434936) (278709281626165028100995045862187301604730349185556107674285792005408987738630293914551795517138814848071984604419589115317819380758155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2330404047679009825924950444302149436652205331242271634618691865635303770379183039558491058551314919823625271044192239684925616402688475879396481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2500636090044033837426125960651238471833578783609299657435630726261900029403171598024569030507260064251764632091295979885538500039893233006159215848964463329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26463332767 : Int) * (117959916149463986569979324288464775726640261889453826051494463649743098138304388975851043131643570010505084607512125887173761 : Int) * (2500636090044033837426125960651238471833578783609299657435630726261900029403171598024569030507260064251764632091295979885538500039893233006159215848964463329 : Int) = (3121612514230682785283781790955448859612105477280644766682031669221336940095487234604552481416753580823857739714082975339874334493926687 : Int) * 1073048295009 * 2330404047679009825924950444302149436652205331242271634618691865635303770379183039558491058551314919823625271044192239684925616402688475879396481 := rfl
  have hBridge32 : ((-q11EdgeS004G024082P00LogY) * q11EdgeS004G024082P00LogP6) = N3.frac (3121612514230682785283781790955448859612105477280644766682031669221336940095487234604552481416753580823857739714082975339874334493926687) (2500636090044033837426125960651238471833578783609299657435630726261900029403171598024569030507260064251764632091295979885538500039893233006159215848964463329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1073048295009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-26463332767 : Int) * (-26463332767 : Int) * (1151432643421721894310081 : Int) = (700307981136975876289 : Int) * 1073048295009 * 1073048295009 := rfl
  have hBridge37 : (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogY) = N3.frac (700307981136975876289) (1151432643421721894310081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G024082P00LogY ^ 2) = (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogY) := pow_two q11EdgeS004G024082P00LogY
  have hBridge39 : (q11EdgeS004G024082P00LogY ^ 2) = N3.frac (700307981136975876289) (1151432643421721894310081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1151432643421721894310081 - (700307981136975876289 : Int) * 1) * (1151432643421721894310081 : Int) = (1150732335440584918433792 : Int) * 1 * 1151432643421721894310081 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G024082P00LogY ^ 2)) = N3.frac (1150732335440584918433792) (1151432643421721894310081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2500636090044033837426125960651238471833578783609299657435630726261900029403171598024569030507260064251764632091295979885538500039893233006159215848964463329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1151432643421721894310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2499115188737490280472753198991809295993860854102376659506164423452081157376408035243581458854449053675640284992364651958601828700891913018940376649278947328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1150732335440584918433792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3121612514230682785283781790955448859612105477280644766682031669221336940095487234604552481416753580823857739714082975339874334493926687 : Int) * 1151432643421721894310081 * (2499115188737490280472753198991809295993860854102376659506164423452081157376408035243581458854449053675640284992364651958601828700891913018940376649278947328 : Int) = (3121612514230682785283781790955448859612105477280644766682031669221336940095487234604552481416753580823857739714082975339874334493926687 : Int) * 2500636090044033837426125960651238471833578783609299657435630726261900029403171598024569030507260064251764632091295979885538500039893233006159215848964463329 * (1150732335440584918433792 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G024082P00LogY) * q11EdgeS004G024082P00LogP6) / ((1 : Rat) - (q11EdgeS004G024082P00LogY ^ 2))) = N3.frac (3121612514230682785283781790955448859612105477280644766682031669221336940095487234604552481416753580823857739714082975339874334493926687) (2499115188737490280472753198991809295993860854102376659506164423452081157376408035243581458854449053675640284992364651958601828700891913018940376649278947328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2499115188737490280472753198991809295993860854102376659506164423452081157376408035243581458854449053675640284992364651958601828700891913018940376649278947328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1249557594368745140236376599495904647996930427051188329753082211726040578688204017621790729427224526837820142496182325979300914350445956509470188324639473664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3121612514230682785283781790955448859612105477280644766682031669221336940095487234604552481416753580823857739714082975339874334493926687 : Int) * (1249557594368745140236376599495904647996930427051188329753082211726040578688204017621790729427224526837820142496182325979300914350445956509470188324639473664 : Int) = (3121612514230682785283781790955448859612105477280644766682031669221336940095487234604552481416753580823857739714082975339874334493926687 : Int) * 1 * 2499115188737490280472753198991809295993860854102376659506164423452081157376408035243581458854449053675640284992364651958601828700891913018940376649278947328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G024082P00LogY) * q11EdgeS004G024082P00LogP6) / ((1 : Rat) - (q11EdgeS004G024082P00LogY ^ 2)))) = N3.frac (3121612514230682785283781790955448859612105477280644766682031669221336940095487234604552481416753580823857739714082975339874334493926687) (1249557594368745140236376599495904647996930427051188329753082211726040578688204017621790729427224526837820142496182325979300914350445956509470188324639473664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G024082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G024082P00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G024082P00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G024082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1046584962243 : Int) * 549755813888 - (523292481121 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G024082P00LogUp - q11EdgeS004G024082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1046584962242 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (523292481121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1046584962242 : Int) = (1 : Int) * 1099511627776 * (523292481121 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G024082P00LogUp - q11EdgeS004G024082P00LogDown) / q11EdgeS004G024082P00LogDown) = N3.frac (1) (1046584962242) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (278709281626165028100995045862187301604730349185556107674285792005408987738630293914551795517138814848071984604419589115317819380758155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1249557594368745140236376599495904647996930427051188329753082211726040578688204017621790729427224526837820142496182325979300914350445956509470188324639473664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (481079673831966878991004990805923289478818214414707506954936651514525622794958546784389430829481442832560754861030195502030852024921693256146022504986197360640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-13749748887419200092482839823263218411617407580580890760004634719526831701370209503764579421679130923272050655371196729215482008434936 : Int) * 1249557594368745140236376599495904647996930427051188329753082211726040578688204017621790729427224526837820142496182325979300914350445956509470188324639473664 - (3121612514230682785283781790955448859612105477280644766682031669221336940095487234604552481416753580823857739714082975339874334493926687 : Int) * 278709281626165028100995045862187301604730349185556107674285792005408987738630293914551795517138814848071984604419589115317819380758155) * (481079673831966878991004990805923289478818214414707506954936651514525622794958546784389430829481442832560754861030195502030852024921693256146022504986197360640 : Int) = (-23733420973412220358657378004476059905644305260657987143123470416776238091607146987510989803129012262777129376630987821283818276962237618654127554727545410463 : Int) * 278709281626165028100995045862187301604730349185556107674285792005408987738630293914551795517138814848071984604419589115317819380758155 * 1249557594368745140236376599495904647996930427051188329753082211726040578688204017621790729427224526837820142496182325979300914350445956509470188324639473664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082P00LogY) * q11EdgeS004G024082P00LogP6) / ((1 : Rat) - (q11EdgeS004G024082P00LogY ^ 2))))) = N3.frac (-23733420973412220358657378004476059905644305260657987143123470416776238091607146987510989803129012262777129376630987821283818276962237618654127554727545410463) (481079673831966878991004990805923289478818214414707506954936651514525622794958546784389430829481442832560754861030195502030852024921693256146022504986197360640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G024082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (481079673831966878991004990805923289478818214414707506954936651514525622794958546784389430829481442832560754861030195502030852024921693256146022504986197360640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (45879332907864272975063799934952095935708829347105742164128937865688860206123213461340849955509323390251231657126445341303906633846444440474130869387264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-23733420973412220358657378004476059905644305260657987143123470416776238091607146987510989803129012262777129376630987821283818276962237618654127554727545410463 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 481079673831966878991004990805923289478818214414707506954936651514525622794958546784389430829481442832560754861030195502030852024921693256146022504986197360640) * (45879332907864272975063799934952095935708829347105742164128937865688860206123213461340849955509323390251231657126445341303906633846444440474130869387264000000000000000000000 : Int) = (61338865099834410222007331440568487507316268720139349200634352952000184677162287321594199929536672031702163733447400436315555547972738205141160567415655659238414898227270801 : Int) * 481079673831966878991004990805923289478818214414707506954936651514525622794958546784389430829481442832560754861030195502030852024921693256146022504986197360640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082P00LogY) * q11EdgeS004G024082P00LogP6) / ((1 : Rat) - (q11EdgeS004G024082P00LogY ^ 2))))) + ((q11EdgeS004G024082P00LogK : Rat) * L2.lo)) = N3.frac (61338865099834410222007331440568487507316268720139349200634352952000184677162287321594199929536672031702163733447400436315555547972738205141160567415655659238414898227270801) (45879332907864272975063799934952095935708829347105742164128937865688860206123213461340849955509323390251231657126445341303906633846444440474130869387264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (278709281626165028100995045862187301604730349185556107674285792005408987738630293914551795517138814848071984604419589115317819380758155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1249557594368745140236376599495904647996930427051188329753082211726040578688204017621790729427224526837820142496182325979300914350445956509470188324639473664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (481079673831966878991004990805923289478818214414707506954936651514525622794958546784389430829481442832560754861030195502030852024921693256146022504986197360640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-13749748887419200092482839823263218411617407580580890760004634719526831701370209503764579421679130923272050655371196729215482008434936 : Int) * 1249557594368745140236376599495904647996930427051188329753082211726040578688204017621790729427224526837820142496182325979300914350445956509470188324639473664 + (3121612514230682785283781790955448859612105477280644766682031669221336940095487234604552481416753580823857739714082975339874334493926687 : Int) * 278709281626165028100995045862187301604730349185556107674285792005408987738630293914551795517138814848071984604419589115317819380758155) * (481079673831966878991004990805923289478818214414707506954936651514525622794958546784389430829481442832560754861030195502030852024921693256146022504986197360640 : Int) = (-23733420973412220356253736368518434160975793281622291521222149199270141621261982602210560359255487092131623965940087564049447817382393727642424317167221861473 : Int) * 278709281626165028100995045862187301604730349185556107674285792005408987738630293914551795517138814848071984604419589115317819380758155 * 1249557594368745140236376599495904647996930427051188329753082211726040578688204017621790729427224526837820142496182325979300914350445956509470188324639473664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082P00LogY) * q11EdgeS004G024082P00LogP6) / ((1 : Rat) - (q11EdgeS004G024082P00LogY ^ 2))))) = N3.frac (-23733420973412220356253736368518434160975793281622291521222149199270141621261982602210560359255487092131623965940087564049447817382393727642424317167221861473) (481079673831966878991004990805923289478818214414707506954936651514525622794958546784389430829481442832560754861030195502030852024921693256146022504986197360640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (481079673831966878991004990805923289478818214414707506954936651514525622794958546784389430829481442832560754861030195502030852024921693256146022504986197360640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1046584962242 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (481079673831966878991004990805923289478818214414707506954936651514525622794958546784389430829481442832560754861030195502030852024921693256146022504986197360640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-23733420973412220356253736368518434160975793281622291521222149199270141621261982602210560359255487092131623965940087564049447817382393727642424317167221861473 : Int) * 1046584962242 + (1 : Int) * 481079673831966878991004990805923289478818214414707506954936651514525622794958546784389430829481442832560754861030195502030852024921693256146022504986197360640) * (481079673831966878991004990805923289478818214414707506954936651514525622794958546784389430829481442832560754861030195502030852024921693256146022504986197360640 : Int) = (-23733420972952554212378139890978839393473925281589470336460309691545042576082837696952877629707505864517854768910454905158005526574567446598050078161667091553 : Int) * 481079673831966878991004990805923289478818214414707506954936651514525622794958546784389430829481442832560754861030195502030852024921693256146022504986197360640 * 1046584962242 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082P00LogY) * q11EdgeS004G024082P00LogP6) / ((1 : Rat) - (q11EdgeS004G024082P00LogY ^ 2))))) + ((q11EdgeS004G024082P00LogUp - q11EdgeS004G024082P00LogDown) / q11EdgeS004G024082P00LogDown)) = N3.frac (-23733420972952554212378139890978839393473925281589470336460309691545042576082837696952877629707505864517854768910454905158005526574567446598050078161667091553) (481079673831966878991004990805923289478818214414707506954936651514525622794958546784389430829481442832560754861030195502030852024921693256146022504986197360640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G024082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (481079673831966878991004990805923289478818214414707506954936651514525622794958546784389430829481442832560754861030195502030852024921693256146022504986197360640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (45879332907864272975063799934952095935708829347105742164128937865688860206123213461340849955509323390251231657126445341303906633846444440474130869387264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-23733420972952554212378139890978839393473925281589470336460309691545042576082837696952877629707505864517854768910454905158005526574567446598050078161667091553 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 481079673831966878991004990805923289478818214414707506954936651514525622794958546784389430829481442832560754861030195502030852024921693256146022504986197360640) * (45879332907864272975063799934952095935708829347105742164128937865688860206123213461340849955509323390251231657126445341303906633846444440474130869387264000000000000000000000 : Int) = (61338865099878247401881884878865869315611746583516001287428328510668379498466053819548298003401744615075047861005106868828881645471606247425185681533823699077424378227764079 : Int) * 481079673831966878991004990805923289478818214414707506954936651514525622794958546784389430829481442832560754861030195502030852024921693256146022504986197360640 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082P00LogY) * q11EdgeS004G024082P00LogP6) / ((1 : Rat) - (q11EdgeS004G024082P00LogY ^ 2))))) + ((q11EdgeS004G024082P00LogUp - q11EdgeS004G024082P00LogDown) / q11EdgeS004G024082P00LogDown)) + ((q11EdgeS004G024082P00LogK : Rat) * L2.hi)) = N3.frac (61338865099878247401881884878865869315611746583516001287428328510668379498466053819548298003401744615075047861005106868828881645471606247425185681533823699077424378227764079) (45879332907864272975063799934952095935708829347105742164128937865688860206123213461340849955509323390251231657126445341303906633846444440474130869387264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (45879332907864272975063799934952095935708829347105742164128937865688860206123213461340849955509323390251231657126445341303906633846444440474130869387264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1470003836962 : Int) * 45879332907864272975063799934952095935708829347105742164128937865688860206123213461340849955509323390251231657126445341303906633846444440474130869387264000000000000000000000 ≤ (61338865099834410222007331440568487507316268720139349200634352952000184677162287321594199929536672031702163733447400436315555547972738205141160567415655659238414898227270801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33975033195865679297893662823726520260337722326557602977918337177761590377027471936218392428894481461828386892296692666774096588536478835564393580283969219915895201465368576 rfl
  have hInt115 : (61338865099834410222007331440568487507316268720139349200634352952000184677162287321594199929536672031702163733447400436315555547972738205141160567415655659238414898227270801 : Int) * 1099511627776 < ((1470003836962 : Int)+1) * 45879332907864272975063799934952095935708829347105742164128937865688860206123213461340849955509323390251231657126445341303906633846444440474130869387264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11904299711998593677170137111225575675371107020548139186210600687927269829095741525122457526614841928422844764829752674529810045309965604909737289103294780084104798534631423 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082P00LogY) * q11EdgeS004G024082P00LogP6) / ((1 : Rat) - (q11EdgeS004G024082P00LogY ^ 2))))) + ((q11EdgeS004G024082P00LogK : Rat) * L2.lo))) = N3.frac (1470003836962) 1099511627776 := root129_rdn_cert (1470003836962 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (45879332907864272975063799934952095935708829347105742164128937865688860206123213461340849955509323390251231657126445341303906633846444440474130869387264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1470003836964 : Int)-1) * 45879332907864272975063799934952095935708829347105742164128937865688860206123213461340849955509323390251231657126445341303906633846444440474130869387264000000000000000000000 < (61338865099878247401881884878865869315611746583516001287428328510668379498466053819548298003401744615075047861005106868828881645471606247425185681533823699077424378227764079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36295189288980964746281712886705669865666164723523160475415273963270474896229605400209782410094457542384574221043315598352273443824884540421363009385235558753576578191458303 rfl
  have hInt119 : (61338865099878247401881884878865869315611746583516001287428328510668379498466053819548298003401744615075047861005106868828881645471606247425185681533823699077424378227764079 : Int) * 1099511627776 ≤ (1470003836964 : Int) * 45879332907864272975063799934952095935708829347105742164128937865688860206123213461340849955509323390251231657126445341303906633846444440474130869387264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9584143618883308228782087048246426070042664623582581688713663902418385309893608061131067545414865847866657436083129742951633190021559900052767860002028441246423421808541696 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082P00LogY) * q11EdgeS004G024082P00LogP6) / ((1 : Rat) - (q11EdgeS004G024082P00LogY ^ 2))))) + ((q11EdgeS004G024082P00LogUp - q11EdgeS004G024082P00LogDown) / q11EdgeS004G024082P00LogDown)) + ((q11EdgeS004G024082P00LogK : Rat) * L2.hi))) = N3.frac (1470003836964) 1099511627776 := root129_rup_cert (1470003836964 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G024082P00LogPositive.lo = N3.frac (735001918481) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G024082P00LogPositive.hi = N3.frac (367500959241) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1470003836962 : Int) * 549755813888 = (735001918481 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082P00LogY) * q11EdgeS004G024082P00LogP6) / ((1 : Rat) - (q11EdgeS004G024082P00LogY ^ 2))))) + ((q11EdgeS004G024082P00LogK : Rat) * L2.lo))) = q11EdgeS004G024082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1470003836964 : Int) * 274877906944 = (367500959241 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G024082P00LogY * q11EdgeS004G024082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082P00LogY) * q11EdgeS004G024082P00LogP6) / ((1 : Rat) - (q11EdgeS004G024082P00LogY ^ 2))))) + ((q11EdgeS004G024082P00LogUp - q11EdgeS004G024082P00LogDown) / q11EdgeS004G024082P00LogDown)) + ((q11EdgeS004G024082P00LogK : Rat) * L2.hi))) = q11EdgeS004G024082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G024082P00LogValue : QI := ⟨((735001918481 : Rat) / 549755813888), ((367500959241 : Rat) / 274877906944)⟩
theorem q11EdgeS004G024082P00LogValue_exact : logI q11EdgeS004G024082P00LogArgument = q11EdgeS004G024082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G024082P00LogArgument q11EdgeS004G024082P00LogK q11EdgeS004G024082P00LogPositive q11EdgeS004G024082P00LogValue q11EdgeS004G024082P00LogK_exact q11EdgeS004G024082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P00LogArgument = N3.frac (131997844426392327431848157603433302443371601) (34668271096992912541193318904224190025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34668271096992912541193318904224190025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34668271096992912541193318904224190024999999 rfl
  have hInt7 : (0 : Int) * 34668271096992912541193318904224190025000000 < (131997844426392327431848157603433302443371601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131997844426392327431848157603433302443371600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G024082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G024082P00LogPositive.lo = N3.frac (735001918481) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G024082P00LogPositive.hi = N3.frac (367500959241) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G024082P00LogValue.lo = N3.frac (735001918481) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G024082P00LogValue.hi = N3.frac (367500959241) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (735001918481 : Int) * 549755813888 = (735001918481 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G024082P00LogPositive.lo = q11EdgeS004G024082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (367500959241 : Int) * 274877906944 = (367500959241 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G024082P00LogPositive.hi = q11EdgeS004G024082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G024082P00AtanMagnitude : Rat := ((10426631674456383134199 : Rat) / 4825266453950000000000)
def q11EdgeS004G024082P00AtanReduced : Rat := ((4825266453950000000000 : Rat) / 10426631674456383134199)
def q11EdgeS004G024082P00AtanRatio : Rat := ((-776098766556383134199 : Rat) / 25678529802862766268398)
def q11EdgeS004G024082P00AtanDown : Rat := ((-8307812253 : Rat) / 274877906944)
def q11EdgeS004G024082P00AtanUp : Rat := ((-33231249011 : Rat) / 1099511627776)
def q11EdgeS004G024082P00AtanIndex : Nat := 2
theorem q11EdgeS004G024082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G024082P00AtanArgument = q11EdgeS004G024082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G024082P00AtanArgument = N3.frac (10426631674456383134199) (4825266453950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt5 : (0 : Int) * 4825266453950000000000 ≤ (10426631674456383134199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10426631674456383134199 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G024082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G024082P00AtanMagnitude = N3.frac (10426631674456383134199) (4825266453950000000000) := rfl
  have hInt8 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10426631674456383134199 : Int) * 4825266453950000000000 = (10426631674456383134199 : Int) * 4825266453950000000000 := rfl
  have hBridge11 : q11EdgeS004G024082P00AtanArgument = q11EdgeS004G024082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G024082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G024082P00AtanMagnitude = q11EdgeS004G024082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G024082P00AtanMagnitude = N3.frac (10426631674456383134199) (4825266453950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt5 : (1 : Int) * 4825266453950000000000 < (10426631674456383134199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5601365220506383134198 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G024082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10426631674456383134199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10426631674456383134199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4825266453950000000000 * (10426631674456383134199 : Int) = (4825266453950000000000 : Int) * 1 * (10426631674456383134199 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G024082P00AtanMagnitude) = N3.frac (4825266453950000000000) (10426631674456383134199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G024082P00AtanReduced = N3.frac (4825266453950000000000) (10426631674456383134199) := rfl
  have hInt14 : (10426631674456383134199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10426631674456383134199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4825266453950000000000 : Int) * 10426631674456383134199 = (4825266453950000000000 : Int) * 10426631674456383134199 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G024082P00AtanMagnitude) = q11EdgeS004G024082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G024082P00AtanIndex_exact : atIdx q11EdgeS004G024082P00AtanReduced = q11EdgeS004G024082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G024082P00AtanReduced = N3.frac (4825266453950000000000) (10426631674456383134199) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (10426631674456383134199 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10426631674456383134198 rfl
  have hInt12 : (1 : Int) * 10426631674456383134199 ≤ (4825266453950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28175499957143616865801 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G024082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (10426631674456383134199 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10426631674456383134198 rfl
  have hInt24 : (3 : Int) * 10426631674456383134199 ≤ (4825266453950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7322236608230850597403 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G024082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (10426631674456383134199 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10426631674456383134198 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (4825266453950000000000 : Int) * 8 < (5 : Int) * 10426631674456383134199 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13531026740681915670994 rfl
  have hBridge37 : q11EdgeS004G024082P00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G024082P00AtanIndex]
theorem q11EdgeS004G024082P00AtanRatio_exact : (q11EdgeS004G024082P00AtanReduced - (q11EdgeS004G024082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G024082P00AtanReduced * ((q11EdgeS004G024082P00AtanIndex : Rat) / 4)) = q11EdgeS004G024082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G024082P00AtanReduced = N3.frac (4825266453950000000000) (10426631674456383134199) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G024082P00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G024082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G024082P00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G024082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10426631674456383134199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20853263348912766268398 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4825266453950000000000 : Int) * 2 - (1 : Int) * 10426631674456383134199) * (20853263348912766268398 : Int) = (-776098766556383134199 : Int) * 10426631674456383134199 * 2 := rfl
  have hBridge16 : (q11EdgeS004G024082P00AtanReduced - ((q11EdgeS004G024082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-776098766556383134199) (20853263348912766268398) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10426631674456383134199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10426631674456383134199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4825266453950000000000 : Int) * (1 : Int) * (10426631674456383134199 : Int) = (2412633226975000000000 : Int) * 10426631674456383134199 * 2 := rfl
  have hBridge22 : (q11EdgeS004G024082P00AtanReduced * ((q11EdgeS004G024082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (2412633226975000000000) (10426631674456383134199) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10426631674456383134199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10426631674456383134199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 10426631674456383134199 + (2412633226975000000000 : Int) * 1) * (10426631674456383134199 : Int) = (12839264901431383134199 : Int) * 1 * 10426631674456383134199 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G024082P00AtanReduced * ((q11EdgeS004G024082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12839264901431383134199) (10426631674456383134199) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (20853263348912766268398 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10426631674456383134199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25678529802862766268398 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12839264901431383134199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-776098766556383134199 : Int) * 10426631674456383134199 * (25678529802862766268398 : Int) = (-776098766556383134199 : Int) * 20853263348912766268398 * (12839264901431383134199 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G024082P00AtanReduced - ((q11EdgeS004G024082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G024082P00AtanReduced * ((q11EdgeS004G024082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-776098766556383134199) (25678529802862766268398) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G024082P00AtanRatio = N3.frac (-776098766556383134199) (25678529802862766268398) := rfl
  have hInt35 : (25678529802862766268398 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (25678529802862766268398 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-776098766556383134199 : Int) * 25678529802862766268398 = (-776098766556383134199 : Int) * 25678529802862766268398 := rfl
  have hBridge38 : ((q11EdgeS004G024082P00AtanReduced - ((q11EdgeS004G024082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G024082P00AtanReduced * ((q11EdgeS004G024082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G024082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G024082P00AtanDown_exact : rdn q11EdgeS004G024082P00AtanRatio = q11EdgeS004G024082P00AtanDown := by
  have hBridge1 : q11EdgeS004G024082P00AtanRatio = N3.frac (-776098766556383134199) (25678529802862766268398) := rfl
  have hInt2 : 0 < (25678529802862766268398 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-33231249012 : Int) * 25678529802862766268398 ≤ (-776098766556383134199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9641206362032820411352 rfl
  have hInt4 : (-776098766556383134199 : Int) * 1099511627776 < ((-33231249012 : Int)+1) * 25678529802862766268398 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16037323440829945857045 rfl
  have hBridge5 : (rdn q11EdgeS004G024082P00AtanRatio) = N3.frac (-33231249012) 1099511627776 := root129_rdn_cert (-33231249012 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G024082P00AtanDown = N3.frac (-8307812253) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-33231249012 : Int) * 274877906944 = (-8307812253 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G024082P00AtanRatio) = q11EdgeS004G024082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G024082P00AtanUp_exact : rup q11EdgeS004G024082P00AtanRatio = q11EdgeS004G024082P00AtanUp := by
  have hBridge1 : q11EdgeS004G024082P00AtanRatio = N3.frac (-776098766556383134199) (25678529802862766268398) := rfl
  have hInt2 : 0 < (25678529802862766268398 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-33231249011 : Int)-1) * 25678529802862766268398 < (-776098766556383134199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9641206362032820411351 rfl
  have hInt4 : (-776098766556383134199 : Int) * 1099511627776 ≤ (-33231249011 : Int) * 25678529802862766268398 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16037323440829945857046 rfl
  have hBridge5 : (rup q11EdgeS004G024082P00AtanRatio) = N3.frac (-33231249011) 1099511627776 := root129_rup_cert (-33231249011 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G024082P00AtanUp = N3.frac (-33231249011) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-33231249011 : Int) * 1099511627776 = (-33231249011 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G024082P00AtanRatio) = q11EdgeS004G024082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G024082P00AtanH0 : Rat := ((947822242380627012429676210059519755436704946719837718029662963320326860222966004311389784788531946720692653784049957 : Rat) / (385 * 2 ^ 380))
def q11EdgeS004G024082P00AtanH1 : Rat := ((12541268697532815221577730436145043224567263935193159455102603297638418199950676805377212398601 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS004G024082P00AtanH2 : Rat := ((33192997860104449786436176319865599870466750888416499226194251439159317 : Rat) / (385 * 2 ^ 228))
def q11EdgeS004G024082P00AtanH3 : Rat := ((62754314736005038133451260207499192794014426551 : Rat) / (77 * 2 ^ 152))
def q11EdgeS004G024082P00AtanH4 : Rat := ((830515323285177685186415 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G024082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G024082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G024082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G024082P00AtanP1 : Rat := ((69019744431096936009 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G024082P00AtanP2 : Rat := ((4763725121333936510895691628347840848081 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G024082P00AtanP3 : Rat := ((328791090414464540290435635649179823466959667742491147448729 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G024082P00AtanP4 : Rat := ((22693077031628028132657306434569198721842462256381625329746136387329709321382561 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G024082P00AtanP5 : Rat := ((1566270377078162381891861042838537441216475760137646688481341205103565063339900223989012714825539049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G024082P00AtanP6 : Rat := ((108103581135932596108663353598035527869661188562155429085988626248991061046090230773673315067439890866216229005683715441 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G024082P00AtanH6_exact : hsum (-q11EdgeS004G024082P00AtanDown ^ 2) 6 0 = q11EdgeS004G024082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G024082P00AtanDown = N3.frac (-8307812253) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8307812253 : Int) * (-8307812253 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (69019744431096936009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G024082P00AtanDown * q11EdgeS004G024082P00AtanDown) = N3.frac (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P00AtanDown ^ 2) = (q11EdgeS004G024082P00AtanDown * q11EdgeS004G024082P00AtanDown) := pow_two q11EdgeS004G024082P00AtanDown
  have hBridge8 : (q11EdgeS004G024082P00AtanDown ^ 2) = N3.frac (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P00AtanDown ^ 2)) = N3.frac (-69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G024082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G024082P00AtanH5_exact : hsum (-q11EdgeS004G024082P00AtanDown ^ 2) 5 1 = q11EdgeS004G024082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G024082P00AtanDown = N3.frac (-8307812253) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8307812253 : Int) * (-8307812253 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (69019744431096936009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G024082P00AtanDown * q11EdgeS004G024082P00AtanDown) = N3.frac (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P00AtanDown ^ 2) = (q11EdgeS004G024082P00AtanDown * q11EdgeS004G024082P00AtanDown) := pow_two q11EdgeS004G024082P00AtanDown
  have hBridge8 : (q11EdgeS004G024082P00AtanDown ^ 2) = N3.frac (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P00AtanDown ^ 2)) = N3.frac (-69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-69019744431096936009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P00AtanDown ^ 2)) * q11EdgeS004G024082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G024082P00AtanDown ^ 2)) * q11EdgeS004G024082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G024082P00AtanDown ^ 2)) * q11EdgeS004G024082P00AtanH6)) = q11EdgeS004G024082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P00AtanDown ^ 2) 5 0 q11EdgeS004G024082P00AtanH6 q11EdgeS004G024082P00AtanH5 q11EdgeS004G024082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cc7e1952b413b328 : q11EdgeS004G024082P00AtanH4 = N3.frac (830515323285177685186415) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G024082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P00AtanH4_exact : hsum (-q11EdgeS004G024082P00AtanDown ^ 2) 4 2 = q11EdgeS004G024082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G024082P00AtanDown = N3.frac (-8307812253) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8307812253 : Int) * (-8307812253 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (69019744431096936009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G024082P00AtanDown * q11EdgeS004G024082P00AtanDown) = N3.frac (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P00AtanDown ^ 2) = (q11EdgeS004G024082P00AtanDown * q11EdgeS004G024082P00AtanDown) := pow_two q11EdgeS004G024082P00AtanDown
  have hBridge8 : (q11EdgeS004G024082P00AtanDown ^ 2) = N3.frac (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P00AtanDown ^ 2)) = N3.frac (-69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P00AtanH4 = N3.frac (830515323285177685186415) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_cc7e1952b413b328
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-69019744431096936009 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-69019744431096936009 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P00AtanDown ^ 2)) * q11EdgeS004G024082P00AtanH5) = N3.frac (-69019744431096936009) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-69019744431096936009 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830515323285177685186415 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G024082P00AtanDown ^ 2)) * q11EdgeS004G024082P00AtanH5)) = N3.frac (830515323285177685186415) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830515323285177685186415 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830515323285177685186415 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G024082P00AtanDown ^ 2)) * q11EdgeS004G024082P00AtanH5)) = q11EdgeS004G024082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P00AtanDown ^ 2) 4 1 q11EdgeS004G024082P00AtanH5 q11EdgeS004G024082P00AtanH4 q11EdgeS004G024082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0947e34451ba7c31 : q11EdgeS004G024082P00AtanH3 = N3.frac (62754314736005038133451260207499192794014426551) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G024082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P00AtanH3_exact : hsum (-q11EdgeS004G024082P00AtanDown ^ 2) 3 3 = q11EdgeS004G024082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G024082P00AtanDown = N3.frac (-8307812253) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8307812253 : Int) * (-8307812253 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (69019744431096936009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G024082P00AtanDown * q11EdgeS004G024082P00AtanDown) = N3.frac (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P00AtanDown ^ 2) = (q11EdgeS004G024082P00AtanDown * q11EdgeS004G024082P00AtanDown) := pow_two q11EdgeS004G024082P00AtanDown
  have hBridge8 : (q11EdgeS004G024082P00AtanDown ^ 2) = N3.frac (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P00AtanDown ^ 2)) = N3.frac (-69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P00AtanH3 = N3.frac (62754314736005038133451260207499192794014426551) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0947e34451ba7c31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P00AtanH4 = N3.frac (830515323285177685186415) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_cc7e1952b413b328
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-69019744431096936009 : Int) * (830515323285177685186415 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-6369106151028090444760349754084743832346415 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P00AtanDown ^ 2)) * q11EdgeS004G024082P00AtanH4) = N3.frac (-6369106151028090444760349754084743832346415) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-6369106151028090444760349754084743832346415 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62754314736005038133451260207499192794014426551 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G024082P00AtanDown ^ 2)) * q11EdgeS004G024082P00AtanH4)) = N3.frac (62754314736005038133451260207499192794014426551) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62754314736005038133451260207499192794014426551 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62754314736005038133451260207499192794014426551 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G024082P00AtanDown ^ 2)) * q11EdgeS004G024082P00AtanH4)) = q11EdgeS004G024082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P00AtanDown ^ 2) 3 2 q11EdgeS004G024082P00AtanH4 q11EdgeS004G024082P00AtanH3 q11EdgeS004G024082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_26553adce7268943 : q11EdgeS004G024082P00AtanH2 = N3.frac (33192997860104449786436176319865599870466750888416499226194251439159317) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G024082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P00AtanH2_exact : hsum (-q11EdgeS004G024082P00AtanDown ^ 2) 2 4 = q11EdgeS004G024082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G024082P00AtanDown = N3.frac (-8307812253) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8307812253 : Int) * (-8307812253 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (69019744431096936009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G024082P00AtanDown * q11EdgeS004G024082P00AtanDown) = N3.frac (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P00AtanDown ^ 2) = (q11EdgeS004G024082P00AtanDown * q11EdgeS004G024082P00AtanDown) := pow_two q11EdgeS004G024082P00AtanDown
  have hBridge8 : (q11EdgeS004G024082P00AtanDown ^ 2) = N3.frac (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P00AtanDown ^ 2)) = N3.frac (-69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P00AtanH2 = N3.frac (33192997860104449786436176319865599870466750888416499226194251439159317) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_26553adce7268943
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P00AtanH3 = N3.frac (62754314736005038133451260207499192794014426551) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0947e34451ba7c31
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-69019744431096936009 : Int) * (62754314736005038133451260207499192794014426551 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-4331286765027688118717253468517023890842208030697214105079277574959 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P00AtanDown ^ 2)) * q11EdgeS004G024082P00AtanH3) = N3.frac (-4331286765027688118717253468517023890842208030697214105079277574959) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-4331286765027688118717253468517023890842208030697214105079277574959 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33192997860104449786436176319865599870466750888416499226194251439159317 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G024082P00AtanDown ^ 2)) * q11EdgeS004G024082P00AtanH3)) = N3.frac (33192997860104449786436176319865599870466750888416499226194251439159317) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33192997860104449786436176319865599870466750888416499226194251439159317 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33192997860104449786436176319865599870466750888416499226194251439159317 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G024082P00AtanDown ^ 2)) * q11EdgeS004G024082P00AtanH3)) = q11EdgeS004G024082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P00AtanDown ^ 2) 2 3 q11EdgeS004G024082P00AtanH3 q11EdgeS004G024082P00AtanH2 q11EdgeS004G024082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a4f0c782d822d4c2 : q11EdgeS004G024082P00AtanH1 = N3.frac (12541268697532815221577730436145043224567263935193159455102603297638418199950676805377212398601) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G024082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P00AtanH1_exact : hsum (-q11EdgeS004G024082P00AtanDown ^ 2) 1 5 = q11EdgeS004G024082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G024082P00AtanDown = N3.frac (-8307812253) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8307812253 : Int) * (-8307812253 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (69019744431096936009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G024082P00AtanDown * q11EdgeS004G024082P00AtanDown) = N3.frac (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P00AtanDown ^ 2) = (q11EdgeS004G024082P00AtanDown * q11EdgeS004G024082P00AtanDown) := pow_two q11EdgeS004G024082P00AtanDown
  have hBridge8 : (q11EdgeS004G024082P00AtanDown ^ 2) = N3.frac (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P00AtanDown ^ 2)) = N3.frac (-69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P00AtanH1 = N3.frac (12541268697532815221577730436145043224567263935193159455102603297638418199950676805377212398601) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a4f0c782d822d4c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P00AtanH2 = N3.frac (33192997860104449786436176319865599870466750888416499226194251439159317) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_26553adce7268943
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-69019744431096936009 : Int) * (33192997860104449786436176319865599870466750888416499226194251439159317 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-2290972229206356611965001485575415836593789929669282938673956794856868863825768237505145853 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P00AtanDown ^ 2)) * q11EdgeS004G024082P00AtanH2) = N3.frac (-2290972229206356611965001485575415836593789929669282938673956794856868863825768237505145853) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-2290972229206356611965001485575415836593789929669282938673956794856868863825768237505145853 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12541268697532815221577730436145043224567263935193159455102603297638418199950676805377212398601 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G024082P00AtanDown ^ 2)) * q11EdgeS004G024082P00AtanH2)) = N3.frac (12541268697532815221577730436145043224567263935193159455102603297638418199950676805377212398601) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12541268697532815221577730436145043224567263935193159455102603297638418199950676805377212398601 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12541268697532815221577730436145043224567263935193159455102603297638418199950676805377212398601 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G024082P00AtanDown ^ 2)) * q11EdgeS004G024082P00AtanH2)) = q11EdgeS004G024082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P00AtanDown ^ 2) 1 4 q11EdgeS004G024082P00AtanH2 q11EdgeS004G024082P00AtanH1 q11EdgeS004G024082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_da15bd9da5106cfd : q11EdgeS004G024082P00AtanH0 = N3.frac (947822242380627012429676210059519755436704946719837718029662963320326860222966004311389784788531946720692653784049957) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G024082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P00AtanH0_exact : hsum (-q11EdgeS004G024082P00AtanDown ^ 2) 0 6 = q11EdgeS004G024082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G024082P00AtanDown = N3.frac (-8307812253) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8307812253 : Int) * (-8307812253 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (69019744431096936009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G024082P00AtanDown * q11EdgeS004G024082P00AtanDown) = N3.frac (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P00AtanDown ^ 2) = (q11EdgeS004G024082P00AtanDown * q11EdgeS004G024082P00AtanDown) := pow_two q11EdgeS004G024082P00AtanDown
  have hBridge8 : (q11EdgeS004G024082P00AtanDown ^ 2) = N3.frac (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P00AtanDown ^ 2)) = N3.frac (-69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P00AtanH0 = N3.frac (947822242380627012429676210059519755436704946719837718029662963320326860222966004311389784788531946720692653784049957) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_da15bd9da5106cfd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P00AtanH1 = N3.frac (12541268697532815221577730436145043224567263935193159455102603297638418199950676805377212398601) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a4f0c782d822d4c2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-69019744431096936009 : Int) * (12541268697532815221577730436145043224567263935193159455102603297638418199950676805377212398601 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-288531720115143615788192350185951748026279475737092417842846719335819903685626025765996969636335886216832232707803 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P00AtanDown ^ 2)) * q11EdgeS004G024082P00AtanH1) = N3.frac (-288531720115143615788192350185951748026279475737092417842846719335819903685626025765996969636335886216832232707803) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-288531720115143615788192350185951748026279475737092417842846719335819903685626025765996969636335886216832232707803 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947822242380627012429676210059519755436704946719837718029662963320326860222966004311389784788531946720692653784049957 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G024082P00AtanDown ^ 2)) * q11EdgeS004G024082P00AtanH1)) = N3.frac (947822242380627012429676210059519755436704946719837718029662963320326860222966004311389784788531946720692653784049957) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947822242380627012429676210059519755436704946719837718029662963320326860222966004311389784788531946720692653784049957 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947822242380627012429676210059519755436704946719837718029662963320326860222966004311389784788531946720692653784049957 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G024082P00AtanDown ^ 2)) * q11EdgeS004G024082P00AtanH1)) = q11EdgeS004G024082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P00AtanDown ^ 2) 0 5 q11EdgeS004G024082P00AtanH1 q11EdgeS004G024082P00AtanH0 q11EdgeS004G024082P00AtanH1_exact hBridge33
theorem q11EdgeS004G024082P00AtanP0_exact : (q11EdgeS004G024082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G024082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G024082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G024082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_91329306814e9b61 : q11EdgeS004G024082P00AtanP1 = N3.frac (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G024082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P00AtanP1_exact : (q11EdgeS004G024082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G024082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G024082P00AtanP1 = N3.frac (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_91329306814e9b61
  have hBridge2 : q11EdgeS004G024082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G024082P00AtanDown = N3.frac (-8307812253) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8307812253 : Int) * (-8307812253 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (69019744431096936009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G024082P00AtanDown * q11EdgeS004G024082P00AtanDown) = N3.frac (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P00AtanDown ^ 2) = (q11EdgeS004G024082P00AtanDown * q11EdgeS004G024082P00AtanDown) := pow_two q11EdgeS004G024082P00AtanDown
  have hBridge10 : (q11EdgeS004G024082P00AtanDown ^ 2) = N3.frac (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (69019744431096936009 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (69019744431096936009 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P00AtanP0 * (q11EdgeS004G024082P00AtanDown ^ 2)) = N3.frac (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69019744431096936009 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (69019744431096936009 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P00AtanP0 * (q11EdgeS004G024082P00AtanDown ^ 2)) = q11EdgeS004G024082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P00AtanDown ^ 2) 0 q11EdgeS004G024082P00AtanP0 q11EdgeS004G024082P00AtanP1 q11EdgeS004G024082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_285a7c595bd0c1d2 : q11EdgeS004G024082P00AtanP2 = N3.frac (4763725121333936510895691628347840848081) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G024082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P00AtanP2_exact : (q11EdgeS004G024082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G024082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G024082P00AtanP2 = N3.frac (4763725121333936510895691628347840848081) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_285a7c595bd0c1d2
  have hBridge2 : q11EdgeS004G024082P00AtanP1 = N3.frac (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_91329306814e9b61
  have hBridge3 : q11EdgeS004G024082P00AtanDown = N3.frac (-8307812253) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8307812253 : Int) * (-8307812253 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (69019744431096936009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G024082P00AtanDown * q11EdgeS004G024082P00AtanDown) = N3.frac (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P00AtanDown ^ 2) = (q11EdgeS004G024082P00AtanDown * q11EdgeS004G024082P00AtanDown) := pow_two q11EdgeS004G024082P00AtanDown
  have hBridge10 : (q11EdgeS004G024082P00AtanDown ^ 2) = N3.frac (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69019744431096936009 : Int) * (69019744431096936009 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (4763725121333936510895691628347840848081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P00AtanP1 * (q11EdgeS004G024082P00AtanDown ^ 2)) = N3.frac (4763725121333936510895691628347840848081) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4763725121333936510895691628347840848081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (4763725121333936510895691628347840848081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P00AtanP1 * (q11EdgeS004G024082P00AtanDown ^ 2)) = q11EdgeS004G024082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P00AtanDown ^ 2) 1 q11EdgeS004G024082P00AtanP1 q11EdgeS004G024082P00AtanP2 q11EdgeS004G024082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_551a9e7367779491 : q11EdgeS004G024082P00AtanP3 = N3.frac (328791090414464540290435635649179823466959667742491147448729) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G024082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P00AtanP3_exact : (q11EdgeS004G024082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G024082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G024082P00AtanP3 = N3.frac (328791090414464540290435635649179823466959667742491147448729) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_551a9e7367779491
  have hBridge2 : q11EdgeS004G024082P00AtanP2 = N3.frac (4763725121333936510895691628347840848081) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_285a7c595bd0c1d2
  have hBridge3 : q11EdgeS004G024082P00AtanDown = N3.frac (-8307812253) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8307812253 : Int) * (-8307812253 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (69019744431096936009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G024082P00AtanDown * q11EdgeS004G024082P00AtanDown) = N3.frac (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P00AtanDown ^ 2) = (q11EdgeS004G024082P00AtanDown * q11EdgeS004G024082P00AtanDown) := pow_two q11EdgeS004G024082P00AtanDown
  have hBridge10 : (q11EdgeS004G024082P00AtanDown ^ 2) = N3.frac (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4763725121333936510895691628347840848081 : Int) * (69019744431096936009 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (328791090414464540290435635649179823466959667742491147448729 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P00AtanP2 * (q11EdgeS004G024082P00AtanDown ^ 2)) = N3.frac (328791090414464540290435635649179823466959667742491147448729) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (328791090414464540290435635649179823466959667742491147448729 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (328791090414464540290435635649179823466959667742491147448729 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P00AtanP2 * (q11EdgeS004G024082P00AtanDown ^ 2)) = q11EdgeS004G024082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P00AtanDown ^ 2) 2 q11EdgeS004G024082P00AtanP2 q11EdgeS004G024082P00AtanP3 q11EdgeS004G024082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ede0992217f44512 : q11EdgeS004G024082P00AtanP4 = N3.frac (22693077031628028132657306434569198721842462256381625329746136387329709321382561) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G024082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P00AtanP4_exact : (q11EdgeS004G024082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G024082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G024082P00AtanP4 = N3.frac (22693077031628028132657306434569198721842462256381625329746136387329709321382561) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ede0992217f44512
  have hBridge2 : q11EdgeS004G024082P00AtanP3 = N3.frac (328791090414464540290435635649179823466959667742491147448729) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_551a9e7367779491
  have hBridge3 : q11EdgeS004G024082P00AtanDown = N3.frac (-8307812253) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8307812253 : Int) * (-8307812253 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (69019744431096936009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G024082P00AtanDown * q11EdgeS004G024082P00AtanDown) = N3.frac (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P00AtanDown ^ 2) = (q11EdgeS004G024082P00AtanDown * q11EdgeS004G024082P00AtanDown) := pow_two q11EdgeS004G024082P00AtanDown
  have hBridge10 : (q11EdgeS004G024082P00AtanDown ^ 2) = N3.frac (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (328791090414464540290435635649179823466959667742491147448729 : Int) * (69019744431096936009 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (22693077031628028132657306434569198721842462256381625329746136387329709321382561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P00AtanP3 * (q11EdgeS004G024082P00AtanDown ^ 2)) = N3.frac (22693077031628028132657306434569198721842462256381625329746136387329709321382561) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22693077031628028132657306434569198721842462256381625329746136387329709321382561 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (22693077031628028132657306434569198721842462256381625329746136387329709321382561 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P00AtanP3 * (q11EdgeS004G024082P00AtanDown ^ 2)) = q11EdgeS004G024082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P00AtanDown ^ 2) 3 q11EdgeS004G024082P00AtanP3 q11EdgeS004G024082P00AtanP4 q11EdgeS004G024082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_097988474145bceb : q11EdgeS004G024082P00AtanP5 = N3.frac (1566270377078162381891861042838537441216475760137646688481341205103565063339900223989012714825539049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G024082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P00AtanP5_exact : (q11EdgeS004G024082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G024082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G024082P00AtanP5 = N3.frac (1566270377078162381891861042838537441216475760137646688481341205103565063339900223989012714825539049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_097988474145bceb
  have hBridge2 : q11EdgeS004G024082P00AtanP4 = N3.frac (22693077031628028132657306434569198721842462256381625329746136387329709321382561) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ede0992217f44512
  have hBridge3 : q11EdgeS004G024082P00AtanDown = N3.frac (-8307812253) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8307812253 : Int) * (-8307812253 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (69019744431096936009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G024082P00AtanDown * q11EdgeS004G024082P00AtanDown) = N3.frac (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P00AtanDown ^ 2) = (q11EdgeS004G024082P00AtanDown * q11EdgeS004G024082P00AtanDown) := pow_two q11EdgeS004G024082P00AtanDown
  have hBridge10 : (q11EdgeS004G024082P00AtanDown ^ 2) = N3.frac (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22693077031628028132657306434569198721842462256381625329746136387329709321382561 : Int) * (69019744431096936009 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1566270377078162381891861042838537441216475760137646688481341205103565063339900223989012714825539049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P00AtanP4 * (q11EdgeS004G024082P00AtanDown ^ 2)) = N3.frac (1566270377078162381891861042838537441216475760137646688481341205103565063339900223989012714825539049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1566270377078162381891861042838537441216475760137646688481341205103565063339900223989012714825539049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1566270377078162381891861042838537441216475760137646688481341205103565063339900223989012714825539049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P00AtanP4 * (q11EdgeS004G024082P00AtanDown ^ 2)) = q11EdgeS004G024082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P00AtanDown ^ 2) 4 q11EdgeS004G024082P00AtanP4 q11EdgeS004G024082P00AtanP5 q11EdgeS004G024082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ef662157480edafd : q11EdgeS004G024082P00AtanP6 = N3.frac (108103581135932596108663353598035527869661188562155429085988626248991061046090230773673315067439890866216229005683715441) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G024082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P00AtanP6_exact : (q11EdgeS004G024082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G024082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G024082P00AtanP6 = N3.frac (108103581135932596108663353598035527869661188562155429085988626248991061046090230773673315067439890866216229005683715441) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ef662157480edafd
  have hBridge2 : q11EdgeS004G024082P00AtanP5 = N3.frac (1566270377078162381891861042838537441216475760137646688481341205103565063339900223989012714825539049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_097988474145bceb
  have hBridge3 : q11EdgeS004G024082P00AtanDown = N3.frac (-8307812253) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8307812253 : Int) * (-8307812253 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (69019744431096936009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G024082P00AtanDown * q11EdgeS004G024082P00AtanDown) = N3.frac (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P00AtanDown ^ 2) = (q11EdgeS004G024082P00AtanDown * q11EdgeS004G024082P00AtanDown) := pow_two q11EdgeS004G024082P00AtanDown
  have hBridge10 : (q11EdgeS004G024082P00AtanDown ^ 2) = N3.frac (69019744431096936009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1566270377078162381891861042838537441216475760137646688481341205103565063339900223989012714825539049 : Int) * (69019744431096936009 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (108103581135932596108663353598035527869661188562155429085988626248991061046090230773673315067439890866216229005683715441 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P00AtanP5 * (q11EdgeS004G024082P00AtanDown ^ 2)) = N3.frac (108103581135932596108663353598035527869661188562155429085988626248991061046090230773673315067439890866216229005683715441) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108103581135932596108663353598035527869661188562155429085988626248991061046090230773673315067439890866216229005683715441 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (108103581135932596108663353598035527869661188562155429085988626248991061046090230773673315067439890866216229005683715441 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P00AtanP5 * (q11EdgeS004G024082P00AtanDown ^ 2)) = q11EdgeS004G024082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P00AtanDown ^ 2) 5 q11EdgeS004G024082P00AtanP5 q11EdgeS004G024082P00AtanP6 q11EdgeS004G024082P00AtanP5_exact hBridge19
def q11EdgeS004G024082P00AtanSeries : QI := ⟨((-594967495566975789810834302126463201030789185046936618879657622832512238593115081699996864304394706137994080906460033947854268193203008313168212655041 : Rat) / (385 * 2 ^ 494)), ((-594967495549066483590995142413728172403589275095474432654093756507382619246434310192967037035055962412780558628963374804469165127976689044951076308031 : Rat) / (385 * 2 ^ 494))⟩
def q11EdgeS004G024082P00AtanShifted : QI := ⟨((813955777621655167070295922177890562803335161112200277286229669322860598847175658123677693815999459974867088650152564559218182053569670451656658941731186819785652751 : Rat) / (36716461181640625 * 2 ^ 494)), ((162791155524672626321765076046455345246976808609109990919732527180332873991750275136378626763274957876596365307061546930145522125710866555319696177878685976505699837 : Rat) / (7343292236328125 * 2 ^ 494))⟩
def q11EdgeS004G024082P00AtanPositive : QI := ⟨((427176967933220133165725512427650181423694944121180271134640079104077069668979228205050778665637115025625518819220932445970572694292665774037477834991545883796877827 : Rat) / (7343292236328125 * 2 ^ 494)), ((2135884839667808630376546654504134390933476062956988291014642817450173602996165416626092521761729730815510440181880491765866458987711597053056925736967831777375061489 : Rat) / (36716461181640625 * 2 ^ 494))⟩
def q11EdgeS004G024082P00AtanValue : QI := ⟨((312636006219 : Rat) / 274877906944), ((625272012439 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_33e3d999c2c4882c : q11EdgeS004G024082P00AtanSeries.lo = N3.frac (-594967495566975789810834302126463201030789185046936618879657622832512238593115081699996864304394706137994080906460033947854268193203008313168212655041) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G024082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0aa43c84f29ad512 : q11EdgeS004G024082P00AtanSeries.hi = N3.frac (-594967495549066483590995142413728172403589275095474432654093756507382619246434310192967037035055962412780558628963374804469165127976689044951076308031) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G024082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P00AtanSeries_exact : atser q11EdgeS004G024082P00AtanRatio = q11EdgeS004G024082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G024082P00AtanRatio q11EdgeS004G024082P00AtanDown q11EdgeS004G024082P00AtanUp q11EdgeS004G024082P00AtanH0 q11EdgeS004G024082P00AtanP6 q11EdgeS004G024082P00AtanSeries
    q11EdgeS004G024082P00AtanDown_exact q11EdgeS004G024082P00AtanUp_exact q11EdgeS004G024082P00AtanH0_exact q11EdgeS004G024082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P00AtanDown = N3.frac (-8307812253) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G024082P00AtanUp = N3.frac (-33231249011) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G024082P00AtanH0 = N3.frac (947822242380627012429676210059519755436704946719837718029662963320326860222966004311389784788531946720692653784049957) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_da15bd9da5106cfd
  have hBridge7 : q11EdgeS004G024082P00AtanP6 = N3.frac (108103581135932596108663353598035527869661188562155429085988626248991061046090230773673315067439890866216229005683715441) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ef662157480edafd
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-8307812253 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8307812252 rfl
  have hBridge11 : q11EdgeS004G024082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-8307812253 : Int) * (947822242380627012429676210059519755436704946719837718029662963320326860222966004311389784788531946720692653784049957 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-7874329238915708983686047318755080083512620722304779952018392984132901053325375282620614881525198720848113597754217048728723121 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G024082P00AtanDown * q11EdgeS004G024082P00AtanH0) = N3.frac (-7874329238915708983686047318755080083512620722304779952018392984132901053325375282620614881525198720848113597754217048728723121) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G024082P00AtanDown) = N3.frac (8307812253) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-8307812253) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (8307812253 : Int) * (108103581135932596108663353598035527869661188562155429085988626248991061046090230773673315067439890866216229005683715441 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (898104255954280480533653528473831195164894209295218325851048899770005365846179416965120836736406646679333971080873177783305098573 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G024082P00AtanDown) * q11EdgeS004G024082P00AtanP6) = N3.frac (898104255954280480533653528473831195164894209295218325851048899770005365846179416965120836736406646679333971080873177783305098573) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (898104255954280480533653528473831195164894209295218325851048899770005365846179416965120836736406646679333971080873177783305098573 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (69084942765713883117973348344140861166530323791939871219311453828461951218936878228086218210492818975333382390836398291023469121 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G024082P00AtanDown) * q11EdgeS004G024082P00AtanP6) / (13 : Rat)) = N3.frac (69084942765713883117973348344140861166530323791939871219311453828461951218936878228086218210492818975333382390836398291023469121) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt33 : ((-7874329238915708983686047318755080083512620722304779952018392984132901053325375282620614881525198720848113597754217048728723121 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (69084942765713883117973348344140861166530323791939871219311453828461951218936878228086218210492818975333382390836398291023469121 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (-594967495566975789810834302126463201030789185046936618879657622832512238593115081699996864304394706137994080906460033947854268193203008313168212655041 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G024082P00AtanDown * q11EdgeS004G024082P00AtanH0) - (((-q11EdgeS004G024082P00AtanDown) * q11EdgeS004G024082P00AtanP6) / (13 : Rat))) = N3.frac (-594967495566975789810834302126463201030789185046936618879657622832512238593115081699996864304394706137994080906460033947854268193203008313168212655041) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt38 : ((-7874329238915708983686047318755080083512620722304779952018392984132901053325375282620614881525198720848113597754217048728723121 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (69084942765713883117973348344140861166530323791939871219311453828461951218936878228086218210492818975333382390836398291023469121 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (-594967495566975789757638896196863511029949706821948155781429273512718537754245262252081161865813309902367692884380563336847563752258981629080141431871 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G024082P00AtanDown * q11EdgeS004G024082P00AtanH0) + (((-q11EdgeS004G024082P00AtanDown) * q11EdgeS004G024082P00AtanP6) / (13 : Rat))) = N3.frac (-594967495566975789757638896196863511029949706821948155781429273512718537754245262252081161865813309902367692884380563336847563752258981629080141431871) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-33231249011 : Int) * 274877906944 - (-8307812253 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G024082P00AtanUp - q11EdgeS004G024082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt48 : ((-594967495566975789757638896196863511029949706821948155781429273512718537754245262252081161865813309902367692884380563336847563752258981629080141431871 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 494 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (-594967495549066483590995142413728172403589275095474432654093756507382619246434310192967037035055962412780558628963374804469165127976689044951076308031 : Int) * ((385 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G024082P00AtanDown * q11EdgeS004G024082P00AtanH0) + (((-q11EdgeS004G024082P00AtanDown) * q11EdgeS004G024082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G024082P00AtanUp - q11EdgeS004G024082P00AtanDown)) = N3.frac (-594967495549066483590995142413728172403589275095474432654093756507382619246434310192967037035055962412780558628963374804469165127976689044951076308031) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G024082P00AtanSeries.lo = N3.frac (-594967495566975789810834302126463201030789185046936618879657622832512238593115081699996864304394706137994080906460033947854268193203008313168212655041) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_33e3d999c2c4882c
  have hBridge53 : q11EdgeS004G024082P00AtanSeries.hi = N3.frac (-594967495549066483590995142413728172403589275095474432654093756507382619246434310192967037035055962412780558628963374804469165127976689044951076308031) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0aa43c84f29ad512
  have hInt54 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt56 : (-594967495566975789810834302126463201030789185046936618879657622832512238593115081699996864304394706137994080906460033947854268193203008313168212655041 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (-594967495566975789810834302126463201030789185046936618879657622832512238593115081699996864304394706137994080906460033947854268193203008313168212655041 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G024082P00AtanDown * q11EdgeS004G024082P00AtanH0) - (((-q11EdgeS004G024082P00AtanDown) * q11EdgeS004G024082P00AtanP6) / (13 : Rat))) = q11EdgeS004G024082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt60 : (-594967495549066483590995142413728172403589275095474432654093756507382619246434310192967037035055962412780558628963374804469165127976689044951076308031 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (-594967495549066483590995142413728172403589275095474432654093756507382619246434310192967037035055962412780558628963374804469165127976689044951076308031 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G024082P00AtanDown * q11EdgeS004G024082P00AtanH0) + (((-q11EdgeS004G024082P00AtanDown) * q11EdgeS004G024082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G024082P00AtanUp - q11EdgeS004G024082P00AtanDown)) = q11EdgeS004G024082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_31dec3ffe619a468 : q11EdgeS004G024082P00AtanShifted.lo = N3.frac (813955777621655167070295922177890562803335161112200277286229669322860598847175658123677693815999459974867088650152564559218182053569670451656658941731186819785652751) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G024082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_511f073618211a64 : q11EdgeS004G024082P00AtanShifted.hi = N3.frac (162791155524672626321765076046455345246976808609109990919732527180332873991750275136378626763274957876596365307061546930145522125710866555319696177878685976505699837) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G024082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P00AtanShifted_exact : atanS q11EdgeS004G024082P00AtanReduced = q11EdgeS004G024082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G024082P00AtanReduced q11EdgeS004G024082P00AtanRatio q11EdgeS004G024082P00AtanIndex q11EdgeS004G024082P00AtanSeries q11EdgeS004G024082P00AtanShifted
    q11EdgeS004G024082P00AtanIndex_exact q11EdgeS004G024082P00AtanRatio_exact q11EdgeS004G024082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G024082P00AtanSeries.lo = N3.frac (-594967495566975789810834302126463201030789185046936618879657622832512238593115081699996864304394706137994080906460033947854268193203008313168212655041) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_33e3d999c2c4882c
  have hBridge9 : q11EdgeS004G024082P00AtanSeries.hi = N3.frac (-594967495549066483590995142413728172403589275095474432654093756507382619246434310192967037035055962412780558628963374804469165127976689044951076308031) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0aa43c84f29ad512
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((463647609000806116214 : Int) * ((385 * 2 ^ 494 : Nat) : Int) + (-594967495566975789810834302126463201030789185046936618879657622832512238593115081699996864304394706137994080906460033947854268193203008313168212655041 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) = (813955777621655167070295922177890562803335161112200277286229669322860598847175658123677693815999459974867088650152564559218182053569670451656658941731186819785652751 : Int) * 1000000000000000000000 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G024082P00AtanSeries.lo) = N3.frac (813955777621655167070295922177890562803335161112200277286229669322860598847175658123677693815999459974867088650152564559218182053569670451656658941731186819785652751) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt18 : ((463647609000806116215 : Int) * ((385 * 2 ^ 494 : Nat) : Int) + (-594967495549066483590995142413728172403589275095474432654093756507382619246434310192967037035055962412780558628963374804469165127976689044951076308031 : Int) * 1000000000000000000000) * (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) = (162791155524672626321765076046455345246976808609109990919732527180332873991750275136378626763274957876596365307061546930145522125710866555319696177878685976505699837 : Int) * 1000000000000000000000 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G024082P00AtanSeries.hi) = N3.frac (162791155524672626321765076046455345246976808609109990919732527180332873991750275136378626763274957876596365307061546930145522125710866555319696177878685976505699837) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G024082P00AtanShifted.lo = N3.frac (813955777621655167070295922177890562803335161112200277286229669322860598847175658123677693815999459974867088650152564559218182053569670451656658941731186819785652751) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_31dec3ffe619a468
  have hBridge21 : q11EdgeS004G024082P00AtanShifted.hi = N3.frac (162791155524672626321765076046455345246976808609109990919732527180332873991750275136378626763274957876596365307061546930145522125710866555319696177878685976505699837) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_511f073618211a64
  have hInt22 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (813955777621655167070295922177890562803335161112200277286229669322860598847175658123677693815999459974867088650152564559218182053569670451656658941731186819785652751 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) = (813955777621655167070295922177890562803335161112200277286229669322860598847175658123677693815999459974867088650152564559218182053569670451656658941731186819785652751 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G024082P00AtanSeries.lo) = q11EdgeS004G024082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt27 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt28 : (162791155524672626321765076046455345246976808609109990919732527180332873991750275136378626763274957876596365307061546930145522125710866555319696177878685976505699837 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) = (162791155524672626321765076046455345246976808609109990919732527180332873991750275136378626763274957876596365307061546930145522125710866555319696177878685976505699837 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G024082P00AtanSeries.hi) = q11EdgeS004G024082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G024082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8d5244b7d865ecef : q11EdgeS004G024082P00AtanPositive.lo = N3.frac (427176967933220133165725512427650181423694944121180271134640079104077069668979228205050778665637115025625518819220932445970572694292665774037477834991545883796877827) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G024082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6f48960cc193af7a : q11EdgeS004G024082P00AtanPositive.hi = N3.frac (2135884839667808630376546654504134390933476062956988291014642817450173602996165416626092521761729730815510440181880491765866458987711597053056925736967831777375061489) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G024082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P00AtanPositive_exact : atanP q11EdgeS004G024082P00AtanMagnitude = q11EdgeS004G024082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G024082P00AtanMagnitude q11EdgeS004G024082P00AtanReduced q11EdgeS004G024082P00AtanShifted q11EdgeS004G024082P00AtanPositive
    q11EdgeS004G024082P00AtanReduced_exact q11EdgeS004G024082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P00AtanMagnitude = N3.frac (10426631674456383134199) (4825266453950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt7 : (1 : Int) * 4825266453950000000000 < (10426631674456383134199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5601365220506383134198 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G024082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G024082P00AtanShifted.lo = N3.frac (813955777621655167070295922177890562803335161112200277286229669322860598847175658123677693815999459974867088650152564559218182053569670451656658941731186819785652751) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_31dec3ffe619a468
  have hBridge24 : q11EdgeS004G024082P00AtanShifted.hi = N3.frac (162791155524672626321765076046455345246976808609109990919732527180332873991750275136378626763274957876596365307061546930145522125710866555319696177878685976505699837) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_511f073618211a64
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt32 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) - (162791155524672626321765076046455345246976808609109990919732527180332873991750275136378626763274957876596365307061546930145522125710866555319696177878685976505699837 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) = (427176967933220133165725512427650181423694944121180271134640079104077069668979228205050778665637115025625518819220932445970572694292665774037477834991545883796877827 : Int) * 100000000000000000000 * ((7343292236328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G024082P00AtanShifted.hi) = N3.frac (427176967933220133165725512427650181423694944121180271134640079104077069668979228205050778665637115025625518819220932445970572694292665774037477834991545883796877827) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) - (813955777621655167070295922177890562803335161112200277286229669322860598847175658123677693815999459974867088650152564559218182053569670451656658941731186819785652751 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) = (2135884839667808630376546654504134390933476062956988291014642817450173602996165416626092521761729730815510440181880491765866458987711597053056925736967831777375061489 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G024082P00AtanShifted.lo) = N3.frac (2135884839667808630376546654504134390933476062956988291014642817450173602996165416626092521761729730815510440181880491765866458987711597053056925736967831777375061489) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G024082P00AtanPositive.lo = N3.frac (427176967933220133165725512427650181423694944121180271134640079104077069668979228205050778665637115025625518819220932445970572694292665774037477834991545883796877827) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8d5244b7d865ecef
  have hBridge46 : q11EdgeS004G024082P00AtanPositive.hi = N3.frac (2135884839667808630376546654504134390933476062956988291014642817450173602996165416626092521761729730815510440181880491765866458987711597053056925736967831777375061489) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6f48960cc193af7a
  have hInt47 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (427176967933220133165725512427650181423694944121180271134640079104077069668979228205050778665637115025625518819220932445970572694292665774037477834991545883796877827 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) = (427176967933220133165725512427650181423694944121180271134640079104077069668979228205050778665637115025625518819220932445970572694292665774037477834991545883796877827 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G024082P00AtanShifted.hi) = q11EdgeS004G024082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (2135884839667808630376546654504134390933476062956988291014642817450173602996165416626092521761729730815510440181880491765866458987711597053056925736967831777375061489 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) = (2135884839667808630376546654504134390933476062956988291014642817450173602996165416626092521761729730815510440181880491765866458987711597053056925736967831777375061489 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G024082P00AtanShifted.lo) = q11EdgeS004G024082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G024082P00AtanValue_exact : atanI q11EdgeS004G024082P00AtanArgument = q11EdgeS004G024082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G024082P00AtanArgument q11EdgeS004G024082P00AtanMagnitude q11EdgeS004G024082P00AtanPositive q11EdgeS004G024082P00AtanValue
    q11EdgeS004G024082P00AtanMagnitude_exact q11EdgeS004G024082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P00AtanArgument = N3.frac (10426631674456383134199) (4825266453950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt7 : (0 : Int) * 4825266453950000000000 ≤ (10426631674456383134199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10426631674456383134199 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G024082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G024082P00AtanPositive.lo = N3.frac (427176967933220133165725512427650181423694944121180271134640079104077069668979228205050778665637115025625518819220932445970572694292665774037477834991545883796877827) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8d5244b7d865ecef
  have hBridge10 : q11EdgeS004G024082P00AtanPositive.hi = N3.frac (2135884839667808630376546654504134390933476062956988291014642817450173602996165416626092521761729730815510440181880491765866458987711597053056925736967831777375061489) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6f48960cc193af7a
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1250544024876 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) ≤ (427176967933220133165725512427650181423694944121180271134640079104077069668979228205050778665637115025625518819220932445970572694292665774037477834991545883796877827 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 125096905921721365248290157403302663910229923483004544768285619371022532516367366974095857644330754277666715049026895502342908791764020549171509092097682911371722752 rfl
  have hInt13 : (427176967933220133165725512427650181423694944121180271134640079104077069668979228205050778665637115025625518819220932445970572694292665774037477834991545883796877827 : Int) * 1099511627776 < ((1250544024876 : Int)+1) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 250488466538171450089808259306187657250148290556374796819456702333905004810385684196628470380495623502499962601517338814765675782150351276741527707902317088628277247 rfl
  have hBridge14 : (rdn q11EdgeS004G024082P00AtanPositive.lo) = N3.frac (1250544024876) 1099511627776 := root129_rdn_cert (1250544024876 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((1250544024878 : Int)-1) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) < (2135884839667808630376546654504134390933476062956988291014642817450173602996165416626092521761729730815510440181880491765866458987711597053056925736967831777375061489 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 625484547575363950312002961254938089817901707374745703703999542953559416322512358682229308703403167558552639971420526062760027377122027554766768090993106238480318463 rfl
  have hInt17 : (2135884839667808630376546654504134390933476062956988291014642817450173602996165416626092521761729730815510440181880491765866458987711597053056925736967831777375061489 : Int) * 1099511627776 ≤ (1250544024878 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1252442314724100126378489122292513515983989362822151004234712065571078270311252897171392331420728721342280748281300645522782895492449831574798415909006893761519681536 rfl
  have hBridge18 : (rup q11EdgeS004G024082P00AtanPositive.hi) = N3.frac (1250544024878) 1099511627776 := root129_rup_cert (1250544024878 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G024082P00AtanValue.lo = N3.frac (312636006219) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G024082P00AtanValue.hi = N3.frac (625272012439) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1250544024876 : Int) * 274877906944 = (312636006219 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G024082P00AtanPositive.lo) = q11EdgeS004G024082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1250544024878 : Int) * 549755813888 = (625272012439 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G024082P00AtanPositive.hi) = q11EdgeS004G024082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G024082P00 : EV := ⟨⟨((379349260035 : Rat) / 1099511627776), ((379349260039 : Rat) / 1099511627776)⟩, ⟨((735001918481 : Rat) / 1099511627776), ((367500959241 : Rat) / 549755813888)⟩, ⟨((312636006219 : Rat) / 274877906944), ((625272012439 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G024082P00AtU_exact : edge q11EdgeS004G024082P00U q11EdgeS004G024082Y = q11EdgeS004G024082P00 := by
  refine q11Edge082_exact q11EdgeS004G024082P00U q11EdgeS004G024082Y q11EdgeS004G024082P00LogArgument q11EdgeS004G024082P00AtanArgument q11EdgeS004G024082P00LogValue q11EdgeS004G024082P00AtanValue q11EdgeS004G024082P00
    q11EdgeS004G024082P00LogArgument_exact q11EdgeS004G024082P00AtanArgument_exact q11EdgeS004G024082P00LogValue_exact q11EdgeS004G024082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P00U = N3.frac (10426631674456383134199) (5887976825446319005000) := rfl
  have hBridge5 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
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
  have hInt17 : 0 < (5887976825446319005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5887976825446319004999 rfl
  have hInt18 : (0 : Int) * 5887976825446319005000 ≤ (10426631674456383134199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10426631674456383134199 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G024082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1177595365089263801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1177595365089263800 rfl
  have hInt22 : (0 : Int) * 1177595365089263801 ≤ (965053290790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 965053290790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G024082P00LogValue.lo = N3.frac (735001918481) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G024082P00LogValue.hi = N3.frac (367500959241) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (735001918481 : Int) * (1099511627776 : Int) = (735001918481 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P00LogValue.lo) = N3.frac (735001918481) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (367500959241 : Int) * (549755813888 : Int) = (367500959241 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P00LogValue.hi) = N3.frac (367500959241) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G024082P00AtanValue.lo = N3.frac (312636006219) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G024082P00AtanValue.hi = N3.frac (625272012439) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((735001918481 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-364509709295 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P00LogValue.lo) - (1 : Rat)) = N3.frac (-364509709295) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1294779796730769445378982936576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10426631674456383134199 : Int) * (-364509709295 : Int) * (1294779796730769445378982936576000 : Int) = (-760121696116427058680803692535941 : Int) * 5887976825446319005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P00LogValue.lo) - (1 : Rat))) = N3.frac (-760121696116427058680803692535941) (1294779796730769445378982936576000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2528866790489784073005826048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (965053290790000000 : Int) * (312636006219 : Int) * (2528866790489784073005826048 : Int) = (2357112551727256682992265625 : Int) * 1177595365089263801 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G024082Y * q11EdgeS004G024082P00AtanValue.lo) = N3.frac (2357112551727256682992265625) (2528866790489784073005826048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1294779796730769445378982936576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2528866790489784073005826048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1294779796730769445378982936576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-760121696116427058680803692535941 : Int) * 2528866790489784073005826048 + (2357112551727256682992265625 : Int) * 1294779796730769445378982936576000) * (1294779796730769445378982936576000 : Int) = (446719930367928363011236307464059 : Int) * 1294779796730769445378982936576000 * 2528866790489784073005826048 := rfl
  have hBridge57 : ((q11EdgeS004G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P00AtanValue.lo)) = N3.frac (446719930367928363011236307464059) (1294779796730769445378982936576000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((367500959241 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-182254854647 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P00LogValue.hi) - (1 : Rat)) = N3.frac (-182254854647) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3236949491826923613447457341440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10426631674456383134199 : Int) * (-182254854647 : Int) * (3236949491826923613447457341440000 : Int) = (-1900304240285854330864781039772753 : Int) * 5887976825446319005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1900304240285854330864781039772753) (3236949491826923613447457341440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5057733580979568146011652096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (965053290790000000 : Int) * (625272012439 : Int) * (5057733580979568146011652096 : Int) = (4714225103462052844818828125 : Int) * 1177595365089263801 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G024082Y * q11EdgeS004G024082P00AtanValue.hi) = N3.frac (4714225103462052844818828125) (5057733580979568146011652096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3236949491826923613447457341440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5057733580979568146011652096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3236949491826923613447457341440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1900304240285854330864781039772753 : Int) * 5057733580979568146011652096 + (4714225103462052844818828125 : Int) * 3236949491826923613447457341440000) * (3236949491826923613447457341440000 : Int) = (1116799825929859489819268960227247 : Int) * 3236949491826923613447457341440000 * 5057733580979568146011652096 := rfl
  have hBridge77 : ((q11EdgeS004G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P00AtanValue.hi)) = N3.frac (1116799825929859489819268960227247) (3236949491826923613447457341440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1294779796730769445378982936576000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (379349260035 : Int) * 1294779796730769445378982936576000 ≤ (446719930367928363011236307464059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 737187778738934267002193165942784 rfl
  have hInt80 : (446719930367928363011236307464059 : Int) * 1099511627776 < ((379349260035 : Int)+1) * 1294779796730769445378982936576000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 557592017991835178376789770633215 rfl
  have hBridge81 : (rdn ((q11EdgeS004G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P00AtanValue.lo))) = N3.frac (379349260035) 1099511627776 := root129_rdn_cert (379349260035 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3236949491826923613447457341440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((379349260039 : Int)-1) * 3236949491826923613447457341440000 < (1116799825929859489819268960227247 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3169658926903225841976638462492671 rfl
  have hInt84 : (1116799825929859489819268960227247 : Int) * 1099511627776 ≤ (379349260039 : Int) * 3236949491826923613447457341440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67290564923697771470818878947328 rfl
  have hBridge85 : (rup ((q11EdgeS004G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P00AtanValue.hi))) = N3.frac (379349260039) 1099511627776 := root129_rup_cert (379349260039 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G024082P00.g.lo = N3.frac (379349260035) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (379349260035 : Int) * 1099511627776 = (379349260035 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P00AtanValue.lo))) = q11EdgeS004G024082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G024082P00.g.hi = N3.frac (379349260039) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (379349260039 : Int) * 1099511627776 = (379349260039 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P00AtanValue.hi))) = q11EdgeS004G024082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G024082P00.l.lo = N3.frac (735001918481) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735001918481 : Int) * 1099511627776 = (735001918481 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P00LogValue.lo) = q11EdgeS004G024082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G024082P00.l.hi = N3.frac (367500959241) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (367500959241 : Int) * 549755813888 = (367500959241 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P00LogValue.hi) = q11EdgeS004G024082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G024082P00.a.lo = N3.frac (312636006219) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (312636006219 : Int) * 274877906944 = (312636006219 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G024082P00AtanValue.lo = q11EdgeS004G024082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G024082P00.a.hi = N3.frac (625272012439) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (625272012439 : Int) * 549755813888 = (625272012439 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G024082P00AtanValue.hi = q11EdgeS004G024082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G024082P00_exact : edge (q11EdgeS004G024082X - pinnedEdge 0) q11EdgeS004G024082Y = q11EdgeS004G024082P00 := by
  rw [q11EdgeS004G024082P00U_exact]
  exact q11EdgeS004G024082P00AtU_exact

end Li2Lean.P0.Q11Data
end
