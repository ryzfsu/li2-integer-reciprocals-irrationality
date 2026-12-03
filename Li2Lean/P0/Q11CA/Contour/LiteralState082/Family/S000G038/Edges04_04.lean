/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G038.Coordinates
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
def q11EdgeS000G038082P04U : Rat := ((517379561407756159459 : Rat) / 312772648958280205000)
def q11EdgeS000G038082P04LogArgument : Rat := ((268128422563143758918308170574753435172681 : Rat) / 97826729936379579405966631294842025000000)
def q11EdgeS000G038082P04AtanArgument : Rat := ((517379561407756159459 : Rat) / 21137928012500000000)
theorem q11EdgeS000G038082P04U_exact : q11EdgeS000G038082X - pinnedEdge 4 = q11EdgeS000G038082P04U := by
  have hBridge1 : q11EdgeS000G038082X = N3.frac (751959048126466313209) (312772648958280205000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751959048126466313209 : Int) * 32 - (24 : Int) * 312772648958280205000) * (312772648958280205000 : Int) = (517379561407756159459 : Int) * 312772648958280205000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G038082X - pinnedEdge 4) = N3.frac (517379561407756159459) (312772648958280205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G038082P04U = N3.frac (517379561407756159459) (312772648958280205000) := rfl
  have hInt9 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (517379561407756159459 : Int) * 312772648958280205000 = (517379561407756159459 : Int) * 312772648958280205000 := rfl
  have hBridge12 : (q11EdgeS000G038082X - pinnedEdge 4) = q11EdgeS000G038082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G038082P04LogArgument_exact : q11EdgeS000G038082P04U ^ 2 + q11EdgeS000G038082Y ^ 2 = q11EdgeS000G038082P04LogArgument := by
  have hBridge1 : q11EdgeS000G038082P04U = N3.frac (517379561407756159459) (312772648958280205000) := rfl
  have hInt2 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (517379561407756159459 : Int) * (517379561407756159459 : Int) * (97826729936379579405966631294842025000000 : Int) = (267681610562482126718151920574753435172681 : Int) * 312772648958280205000 * 312772648958280205000 := rfl
  have hBridge6 : (q11EdgeS000G038082P04U * q11EdgeS000G038082P04U) = N3.frac (267681610562482126718151920574753435172681) (97826729936379579405966631294842025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P04U ^ 2) = (q11EdgeS000G038082P04U * q11EdgeS000G038082P04U) := pow_two q11EdgeS000G038082P04U
  have hBridge8 : (q11EdgeS000G038082P04U ^ 2) = N3.frac (267681610562482126718151920574753435172681) (97826729936379579405966631294842025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
  have hInt10 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3913069197455183176238665251793681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4227585602500000 : Int) * (4227585602500000 : Int) * (3913069197455183176238665251793681 : Int) = (17872480026465288006250000000000 : Int) * 62554529791656041 * 62554529791656041 := rfl
  have hBridge14 : (q11EdgeS000G038082Y * q11EdgeS000G038082Y) = N3.frac (17872480026465288006250000000000) (3913069197455183176238665251793681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G038082Y ^ 2) = (q11EdgeS000G038082Y * q11EdgeS000G038082Y) := pow_two q11EdgeS000G038082Y
  have hBridge16 : (q11EdgeS000G038082Y ^ 2) = N3.frac (17872480026465288006250000000000) (3913069197455183176238665251793681) := hBridge15.trans hBridge14
  have hInt17 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3913069197455183176238665251793681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((267681610562482126718151920574753435172681 : Int) * 3913069197455183176238665251793681 + (17872480026465288006250000000000 : Int) * 97826729936379579405966631294842025000000) * (97826729936379579405966631294842025000000 : Int) = (268128422563143758918308170574753435172681 : Int) * 97826729936379579405966631294842025000000 * 3913069197455183176238665251793681 := rfl
  have hBridge21 : ((q11EdgeS000G038082P04U ^ 2) + (q11EdgeS000G038082Y ^ 2)) = N3.frac (268128422563143758918308170574753435172681) (97826729936379579405966631294842025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G038082P04LogArgument = N3.frac (268128422563143758918308170574753435172681) (97826729936379579405966631294842025000000) := rfl
  have hInt23 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (268128422563143758918308170574753435172681 : Int) * 97826729936379579405966631294842025000000 = (268128422563143758918308170574753435172681 : Int) * 97826729936379579405966631294842025000000 := rfl
  have hBridge26 : ((q11EdgeS000G038082P04U ^ 2) + (q11EdgeS000G038082Y ^ 2)) = q11EdgeS000G038082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G038082P04AtanArgument_exact : q11EdgeS000G038082P04U / q11EdgeS000G038082Y = q11EdgeS000G038082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G038082P04U = N3.frac (517379561407756159459) (312772648958280205000) := rfl
  have hBridge2 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4227585602500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (517379561407756159459 : Int) * 62554529791656041 * (21137928012500000000 : Int) = (517379561407756159459 : Int) * 312772648958280205000 * (4227585602500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G038082P04U / q11EdgeS000G038082Y) = N3.frac (517379561407756159459) (21137928012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G038082P04AtanArgument = N3.frac (517379561407756159459) (21137928012500000000) := rfl
  have hInt10 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (517379561407756159459 : Int) * 21137928012500000000 = (517379561407756159459 : Int) * 21137928012500000000 := rfl
  have hBridge13 : (q11EdgeS000G038082P04U / q11EdgeS000G038082Y) = q11EdgeS000G038082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G038082P04LogK : Int := 2
def q11EdgeS000G038082P04LogDown : Rat := ((188349798757 : Rat) / 274877906944)
def q11EdgeS000G038082P04LogUp : Rat := ((753399195029 : Rat) / 1099511627776)
def q11EdgeS000G038082P04LogY : Rat := ((-86528108187 : Rat) / 463227705701)
theorem q11EdgeS000G038082P04LogK_exact : logRed q11EdgeS000G038082P04LogArgument = q11EdgeS000G038082P04LogK := by
  have hBridge1 : q11EdgeS000G038082P04LogArgument = N3.frac (268128422563143758918308170574753435172681) (97826729936379579405966631294842025000000) := rfl
  have hInt2 : (97826729936379579405966631294842025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11044302405457422254451571146584437662279 : Int) * 268128422563143758918308170574753435172681 + (30270779614237054834406102066926564006093 : Int) * 97826729936379579405966631294842025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G038082P04LogArgument.num = (268128422563143758918308170574753435172681 : Int) ∧ q11EdgeS000G038082P04LogArgument.den = (97826729936379579405966631294842025000000 : Nat) := N3.canonical hInt2 (-11044302405457422254451571146584437662279) (30270779614237054834406102066926564006093) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 268128422563143758918308170574753435172681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (268128422563143758918308170574753435172681 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 268128422563143758918308170574753435172681 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97826729936379579405966631294842025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97826729936379579405966631294842025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97826729936379579405966631294842025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195653459872759158811933262589684050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (268128422563143758918308170574753435172681 : Int) * 1 * (195653459872759158811933262589684050000000 : Int) = (268128422563143758918308170574753435172681 : Int) * 97826729936379579405966631294842025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G038082P04LogArgument / pow2z (1 : Int)) = N3.frac (268128422563143758918308170574753435172681) (195653459872759158811933262589684050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (195653459872759158811933262589684050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195653459872759158811933262589684049999999 rfl
  have hInt41 : (4 : Int) * 195653459872759158811933262589684050000000 < (268128422563143758918308170574753435172681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21771428198394641507191461365524105518042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G038082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G038082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G038082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 268128422563143758918308170574753435172681 : Int) - (Nat.log2 97826729936379579405966631294842025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G038082P04LogArgument (1) he hBridge42
theorem q11EdgeS000G038082P04LogDown_exact : rdn (q11EdgeS000G038082P04LogArgument / pow2z q11EdgeS000G038082P04LogK) = q11EdgeS000G038082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G038082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G038082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G038082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P04LogArgument = N3.frac (268128422563143758918308170574753435172681) (97826729936379579405966631294842025000000) := rfl
  have hInt10 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391306919745518317623866525179368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (268128422563143758918308170574753435172681 : Int) * 1 * (391306919745518317623866525179368100000000 : Int) = (268128422563143758918308170574753435172681 : Int) * 97826729936379579405966631294842025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P04LogArgument / pow2z q11EdgeS000G038082P04LogK) = N3.frac (268128422563143758918308170574753435172681) (391306919745518317623866525179368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391306919745518317623866525179368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (753399195028 : Int) * 391306919745518317623866525179368100000000 ≤ (268128422563143758918308170574753435172681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 253661403714467885596395142860371155987456 rfl
  have hInt18 : (268128422563143758918308170574753435172681 : Int) * 1099511627776 < ((753399195028 : Int)+1) * 391306919745518317623866525179368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137645516031050432027471382318996944012543 rfl
  have hBridge19 : (rdn (q11EdgeS000G038082P04LogArgument / pow2z q11EdgeS000G038082P04LogK)) = N3.frac (753399195028) 1099511627776 := root129_rdn_cert (753399195028 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G038082P04LogDown = N3.frac (188349798757) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753399195028 : Int) * 274877906944 = (188349798757 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G038082P04LogArgument / pow2z q11EdgeS000G038082P04LogK)) = q11EdgeS000G038082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G038082P04LogUp_exact : rup (q11EdgeS000G038082P04LogArgument / pow2z q11EdgeS000G038082P04LogK) = q11EdgeS000G038082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G038082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G038082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G038082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P04LogArgument = N3.frac (268128422563143758918308170574753435172681) (97826729936379579405966631294842025000000) := rfl
  have hInt10 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391306919745518317623866525179368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (268128422563143758918308170574753435172681 : Int) * 1 * (391306919745518317623866525179368100000000 : Int) = (268128422563143758918308170574753435172681 : Int) * 97826729936379579405966631294842025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P04LogArgument / pow2z q11EdgeS000G038082P04LogK) = N3.frac (268128422563143758918308170574753435172681) (391306919745518317623866525179368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391306919745518317623866525179368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((753399195029 : Int)-1) * 391306919745518317623866525179368100000000 < (268128422563143758918308170574753435172681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 253661403714467885596395142860371155987455 rfl
  have hInt18 : (268128422563143758918308170574753435172681 : Int) * 1099511627776 ≤ (753399195029 : Int) * 391306919745518317623866525179368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137645516031050432027471382318996944012544 rfl
  have hBridge19 : (rup (q11EdgeS000G038082P04LogArgument / pow2z q11EdgeS000G038082P04LogK)) = N3.frac (753399195029) 1099511627776 := root129_rup_cert (753399195029 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G038082P04LogUp = N3.frac (753399195029) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753399195029 : Int) * 1099511627776 = (753399195029 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G038082P04LogArgument / pow2z q11EdgeS000G038082P04LogK)) = q11EdgeS000G038082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G038082P04LogY_exact : logCoordinate q11EdgeS000G038082P04LogDown = q11EdgeS000G038082P04LogY := by
  have hBridge1 : q11EdgeS000G038082P04LogDown = N3.frac (188349798757) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((188349798757 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-86528108187 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G038082P04LogDown - (1 : Rat)) = N3.frac (-86528108187) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((188349798757 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (463227705701 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G038082P04LogDown + (1 : Rat)) = N3.frac (463227705701) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-86528108187 : Int) * 274877906944 * (463227705701 : Int) = (-86528108187 : Int) * 274877906944 * (463227705701 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G038082P04LogDown - (1 : Rat)) / (q11EdgeS000G038082P04LogDown + (1 : Rat))) = N3.frac (-86528108187) (463227705701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G038082P04LogDown = ((q11EdgeS000G038082P04LogDown - (1 : Rat)) / (q11EdgeS000G038082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G038082P04LogDown = N3.frac (-86528108187) (463227705701) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G038082P04LogY = N3.frac (-86528108187) (463227705701) := rfl
  have hInt23 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-86528108187 : Int) * 463227705701 = (-86528108187 : Int) * 463227705701 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G038082P04LogDown = q11EdgeS000G038082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G038082P04LogH0 : Rat := ((177229157123579375413155327932729573651867060364869652805827065738259120132719738575741447067337958797589025765202474412 : Rat) / 175148328271418541904639259331916358239102754994138879625394590629880299351043159228484841398154996773632643329656195385)
def q11EdgeS000G038082P04LogH1 : Rat := ((833764113650574958336404497206645307113515303036109399017220334213989083947951849888283135512449 : Rat) / 2448714753187950777348089205843816393918278783906718638622118248812196237445208347290288167269155)
def q11EdgeS000G038082P04LogH2 : Rat := ((780267881736354338851468811922333459688722014082473550106457159544102752 : Rat) / 3803889475127435655278209434922591807806071818822920122013550186729917385)
def q11EdgeS000G038082P04LogH3 : Rat := ((520627520716815685498457238357439291917195172295 : Rat) / 3545429320458216945949002186535869234418647735677)
def q11EdgeS000G038082P04LogH4 : Rat := ((2427763002176925534758132 : Rat) / 21243410825572214522238699)
def q11EdgeS000G038082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G038082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G038082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G038082P04LogP1 : Rat := ((7487113506421176426969 : Rat) / 214579907329012267901401)
def q11EdgeS000G038082P04LogP2 : Rat := ((56056868658034403465714234669262373390526961 : Rat) / 46044536629327492804532495929037262784657762801)
def q11EdgeS000G038082P04LogP3 : Rat := ((419704138457247309249263706295054630723431734035650153506042011209 : Rat) / 9880232402928404299423920610188550150145641087851740576658571913584201)
def q11EdgeS000G038082P04LogP4 : Rat := ((3142372523744119822081846901630115020308649628810068859173183433246878431188213267895521 : Rat) / 2120099353409481192509168143587719821574267345373782371101401081222680725060786447870379365601)
def q11EdgeS000G038082P04LogP5 : Rat := ((23527299764731398439747420475307327849991409990387849186533086601315568372485507766189515273326020732778705849 : Rat) / 454930722782905303648413660602380151270396766218542544481544391246442335976735478515545042592610381230214657999107001)
def q11EdgeS000G038082P04LogP6 : Rat := ((176151563838140219771638403786193953833065039759058642699876910963474267936943822887462278609209932076552972316135647062449681641681 : Rat) / 97618992335876390087510595236509869880789071194197841648711774152014938498086197601881920431327980765011122817793950133841508309634316808401)
theorem q11EdgeS000G038082P04LogH6_exact : hsum (q11EdgeS000G038082P04LogY ^ 2) 6 0 = q11EdgeS000G038082P04LogH6 := by
  have hBridge1 : q11EdgeS000G038082P04LogY = N3.frac (-86528108187) (463227705701) := rfl
  have hInt2 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86528108187 : Int) * (-86528108187 : Int) * (214579907329012267901401 : Int) = (7487113506421176426969 : Int) * 463227705701 * 463227705701 := rfl
  have hBridge6 : (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogY) = N3.frac (7487113506421176426969) (214579907329012267901401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P04LogY ^ 2) = (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogY) := pow_two q11EdgeS000G038082P04LogY
  have hBridge8 : (q11EdgeS000G038082P04LogY ^ 2) = N3.frac (7487113506421176426969) (214579907329012267901401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G038082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G038082P04LogH5_exact : hsum (q11EdgeS000G038082P04LogY ^ 2) 5 1 = q11EdgeS000G038082P04LogH5 := by
  have hBridge1 : q11EdgeS000G038082P04LogY = N3.frac (-86528108187) (463227705701) := rfl
  have hInt2 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86528108187 : Int) * (-86528108187 : Int) * (214579907329012267901401 : Int) = (7487113506421176426969 : Int) * 463227705701 * 463227705701 := rfl
  have hBridge6 : (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogY) = N3.frac (7487113506421176426969) (214579907329012267901401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P04LogY ^ 2) = (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogY) := pow_two q11EdgeS000G038082P04LogY
  have hBridge8 : (q11EdgeS000G038082P04LogY ^ 2) = N3.frac (7487113506421176426969) (214579907329012267901401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7487113506421176426969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 214579907329012267901401 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G038082P04LogY ^ 2) * q11EdgeS000G038082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G038082P04LogY ^ 2) * q11EdgeS000G038082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G038082P04LogY ^ 2) * q11EdgeS000G038082P04LogH6)) = q11EdgeS000G038082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P04LogY ^ 2) 5 0 q11EdgeS000G038082P04LogH6 q11EdgeS000G038082P04LogH5 q11EdgeS000G038082P04LogH6_exact hBridge32
theorem q11EdgeS000G038082P04LogH4_exact : hsum (q11EdgeS000G038082P04LogY ^ 2) 4 2 = q11EdgeS000G038082P04LogH4 := by
  have hBridge1 : q11EdgeS000G038082P04LogY = N3.frac (-86528108187) (463227705701) := rfl
  have hInt2 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86528108187 : Int) * (-86528108187 : Int) * (214579907329012267901401 : Int) = (7487113506421176426969 : Int) * 463227705701 * 463227705701 := rfl
  have hBridge6 : (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogY) = N3.frac (7487113506421176426969) (214579907329012267901401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P04LogY ^ 2) = (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogY) := pow_two q11EdgeS000G038082P04LogY
  have hBridge8 : (q11EdgeS000G038082P04LogY ^ 2) = N3.frac (7487113506421176426969) (214579907329012267901401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P04LogH4 = N3.frac (2427763002176925534758132) (21243410825572214522238699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2360378980619134946915411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7487113506421176426969 : Int) * (1 : Int) * (2360378980619134946915411 : Int) = (7487113506421176426969 : Int) * 214579907329012267901401 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G038082P04LogY ^ 2) * q11EdgeS000G038082P04LogH5) = N3.frac (7487113506421176426969) (2360378980619134946915411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2360378980619134946915411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21243410825572214522238699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2360378980619134946915411 + (7487113506421176426969 : Int) * 9) * (21243410825572214522238699 : Int) = (2427763002176925534758132 : Int) * 9 * 2360378980619134946915411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G038082P04LogY ^ 2) * q11EdgeS000G038082P04LogH5)) = N3.frac (2427763002176925534758132) (21243410825572214522238699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21243410825572214522238699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21243410825572214522238699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2427763002176925534758132 : Int) * 21243410825572214522238699 = (2427763002176925534758132 : Int) * 21243410825572214522238699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G038082P04LogY ^ 2) * q11EdgeS000G038082P04LogH5)) = q11EdgeS000G038082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P04LogY ^ 2) 4 1 q11EdgeS000G038082P04LogH5 q11EdgeS000G038082P04LogH4 q11EdgeS000G038082P04LogH5_exact hBridge32
theorem q11EdgeS000G038082P04LogH3_exact : hsum (q11EdgeS000G038082P04LogY ^ 2) 3 3 = q11EdgeS000G038082P04LogH3 := by
  have hBridge1 : q11EdgeS000G038082P04LogY = N3.frac (-86528108187) (463227705701) := rfl
  have hInt2 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86528108187 : Int) * (-86528108187 : Int) * (214579907329012267901401 : Int) = (7487113506421176426969 : Int) * 463227705701 * 463227705701 := rfl
  have hBridge6 : (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogY) = N3.frac (7487113506421176426969) (214579907329012267901401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P04LogY ^ 2) = (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogY) := pow_two q11EdgeS000G038082P04LogY
  have hBridge8 : (q11EdgeS000G038082P04LogY ^ 2) = N3.frac (7487113506421176426969) (214579907329012267901401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P04LogH3 = N3.frac (520627520716815685498457238357439291917195172295) (3545429320458216945949002186535869234418647735677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P04LogH4 = N3.frac (2427763002176925534758132) (21243410825572214522238699) := rfl
  have hInt19 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21243410825572214522238699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (506489902922602420849857455219409890631235390811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7487113506421176426969 : Int) * (2427763002176925534758132 : Int) * (506489902922602420849857455219409890631235390811 : Int) = (2019659684887609235514254734004200183708540212 : Int) * 214579907329012267901401 * 21243410825572214522238699 := rfl
  have hBridge23 : ((q11EdgeS000G038082P04LogY ^ 2) * q11EdgeS000G038082P04LogH4) = N3.frac (2019659684887609235514254734004200183708540212) (506489902922602420849857455219409890631235390811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (506489902922602420849857455219409890631235390811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3545429320458216945949002186535869234418647735677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 506489902922602420849857455219409890631235390811 + (2019659684887609235514254734004200183708540212 : Int) * 7) * (3545429320458216945949002186535869234418647735677 : Int) = (520627520716815685498457238357439291917195172295 : Int) * 7 * 506489902922602420849857455219409890631235390811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G038082P04LogY ^ 2) * q11EdgeS000G038082P04LogH4)) = N3.frac (520627520716815685498457238357439291917195172295) (3545429320458216945949002186535869234418647735677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3545429320458216945949002186535869234418647735677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3545429320458216945949002186535869234418647735677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (520627520716815685498457238357439291917195172295 : Int) * 3545429320458216945949002186535869234418647735677 = (520627520716815685498457238357439291917195172295 : Int) * 3545429320458216945949002186535869234418647735677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G038082P04LogY ^ 2) * q11EdgeS000G038082P04LogH4)) = q11EdgeS000G038082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P04LogY ^ 2) 3 2 q11EdgeS000G038082P04LogH4 q11EdgeS000G038082P04LogH3 q11EdgeS000G038082P04LogH4_exact hBridge32
theorem q11EdgeS000G038082P04LogH2_exact : hsum (q11EdgeS000G038082P04LogY ^ 2) 2 4 = q11EdgeS000G038082P04LogH2 := by
  have hBridge1 : q11EdgeS000G038082P04LogY = N3.frac (-86528108187) (463227705701) := rfl
  have hInt2 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86528108187 : Int) * (-86528108187 : Int) * (214579907329012267901401 : Int) = (7487113506421176426969 : Int) * 463227705701 * 463227705701 := rfl
  have hBridge6 : (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogY) = N3.frac (7487113506421176426969) (214579907329012267901401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P04LogY ^ 2) = (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogY) := pow_two q11EdgeS000G038082P04LogY
  have hBridge8 : (q11EdgeS000G038082P04LogY ^ 2) = N3.frac (7487113506421176426969) (214579907329012267901401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P04LogH2 = N3.frac (780267881736354338851468811922333459688722014082473550106457159544102752) (3803889475127435655278209434922591807806071818822920122013550186729917385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P04LogH3 = N3.frac (520627520716815685498457238357439291917195172295) (3545429320458216945949002186535869234418647735677) := rfl
  have hInt19 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3545429320458216945949002186535869234418647735677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (760777895025487131055641886984518361561214363764584024402710037345983477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7487113506421176426969 : Int) * (520627520716815685498457238357439291917195172295 : Int) * (760777895025487131055641886984518361561214363764584024402710037345983477 : Int) = (3897997342173441559165384987563019625501530063577905140749424439623855 : Int) * 214579907329012267901401 * 3545429320458216945949002186535869234418647735677 := rfl
  have hBridge23 : ((q11EdgeS000G038082P04LogY ^ 2) * q11EdgeS000G038082P04LogH3) = N3.frac (3897997342173441559165384987563019625501530063577905140749424439623855) (760777895025487131055641886984518361561214363764584024402710037345983477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (760777895025487131055641886984518361561214363764584024402710037345983477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3803889475127435655278209434922591807806071818822920122013550186729917385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 760777895025487131055641886984518361561214363764584024402710037345983477 + (3897997342173441559165384987563019625501530063577905140749424439623855 : Int) * 5) * (3803889475127435655278209434922591807806071818822920122013550186729917385 : Int) = (780267881736354338851468811922333459688722014082473550106457159544102752 : Int) * 5 * 760777895025487131055641886984518361561214363764584024402710037345983477 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G038082P04LogY ^ 2) * q11EdgeS000G038082P04LogH3)) = N3.frac (780267881736354338851468811922333459688722014082473550106457159544102752) (3803889475127435655278209434922591807806071818822920122013550186729917385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3803889475127435655278209434922591807806071818822920122013550186729917385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3803889475127435655278209434922591807806071818822920122013550186729917385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (780267881736354338851468811922333459688722014082473550106457159544102752 : Int) * 3803889475127435655278209434922591807806071818822920122013550186729917385 = (780267881736354338851468811922333459688722014082473550106457159544102752 : Int) * 3803889475127435655278209434922591807806071818822920122013550186729917385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G038082P04LogY ^ 2) * q11EdgeS000G038082P04LogH3)) = q11EdgeS000G038082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P04LogY ^ 2) 2 3 q11EdgeS000G038082P04LogH3 q11EdgeS000G038082P04LogH2 q11EdgeS000G038082P04LogH3_exact hBridge32
theorem q11EdgeS000G038082P04LogH1_exact : hsum (q11EdgeS000G038082P04LogY ^ 2) 1 5 = q11EdgeS000G038082P04LogH1 := by
  have hBridge1 : q11EdgeS000G038082P04LogY = N3.frac (-86528108187) (463227705701) := rfl
  have hInt2 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86528108187 : Int) * (-86528108187 : Int) * (214579907329012267901401 : Int) = (7487113506421176426969 : Int) * 463227705701 * 463227705701 := rfl
  have hBridge6 : (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogY) = N3.frac (7487113506421176426969) (214579907329012267901401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P04LogY ^ 2) = (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogY) := pow_two q11EdgeS000G038082P04LogY
  have hBridge8 : (q11EdgeS000G038082P04LogY ^ 2) = N3.frac (7487113506421176426969) (214579907329012267901401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P04LogH1 = N3.frac (833764113650574958336404497206645307113515303036109399017220334213989083947951849888283135512449) (2448714753187950777348089205843816393918278783906718638622118248812196237445208347290288167269155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P04LogH2 = N3.frac (780267881736354338851468811922333459688722014082473550106457159544102752) (3803889475127435655278209434922591807806071818822920122013550186729917385) := rfl
  have hInt19 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3803889475127435655278209434922591807806071818822920122013550186729917385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (816238251062650259116029735281272131306092927968906212874039416270732079148402782430096055756385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7487113506421176426969 : Int) * (780267881736354338851468811922333459688722014082473550106457159544102752 : Int) * (816238251062650259116029735281272131306092927968906212874039416270732079148402782430096055756385 : Int) = (5841954195974899740124920641791058602474125022401062047726972647752334933183022486062359918688 : Int) * 214579907329012267901401 * 3803889475127435655278209434922591807806071818822920122013550186729917385 := rfl
  have hBridge23 : ((q11EdgeS000G038082P04LogY ^ 2) * q11EdgeS000G038082P04LogH2) = N3.frac (5841954195974899740124920641791058602474125022401062047726972647752334933183022486062359918688) (816238251062650259116029735281272131306092927968906212874039416270732079148402782430096055756385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (816238251062650259116029735281272131306092927968906212874039416270732079148402782430096055756385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2448714753187950777348089205843816393918278783906718638622118248812196237445208347290288167269155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 816238251062650259116029735281272131306092927968906212874039416270732079148402782430096055756385 + (5841954195974899740124920641791058602474125022401062047726972647752334933183022486062359918688 : Int) * 3) * (2448714753187950777348089205843816393918278783906718638622118248812196237445208347290288167269155 : Int) = (833764113650574958336404497206645307113515303036109399017220334213989083947951849888283135512449 : Int) * 3 * 816238251062650259116029735281272131306092927968906212874039416270732079148402782430096055756385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G038082P04LogY ^ 2) * q11EdgeS000G038082P04LogH2)) = N3.frac (833764113650574958336404497206645307113515303036109399017220334213989083947951849888283135512449) (2448714753187950777348089205843816393918278783906718638622118248812196237445208347290288167269155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2448714753187950777348089205843816393918278783906718638622118248812196237445208347290288167269155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2448714753187950777348089205843816393918278783906718638622118248812196237445208347290288167269155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (833764113650574958336404497206645307113515303036109399017220334213989083947951849888283135512449 : Int) * 2448714753187950777348089205843816393918278783906718638622118248812196237445208347290288167269155 = (833764113650574958336404497206645307113515303036109399017220334213989083947951849888283135512449 : Int) * 2448714753187950777348089205843816393918278783906718638622118248812196237445208347290288167269155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G038082P04LogY ^ 2) * q11EdgeS000G038082P04LogH2)) = q11EdgeS000G038082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P04LogY ^ 2) 1 4 q11EdgeS000G038082P04LogH2 q11EdgeS000G038082P04LogH1 q11EdgeS000G038082P04LogH2_exact hBridge32
theorem q11EdgeS000G038082P04LogH0_exact : hsum (q11EdgeS000G038082P04LogY ^ 2) 0 6 = q11EdgeS000G038082P04LogH0 := by
  have hBridge1 : q11EdgeS000G038082P04LogY = N3.frac (-86528108187) (463227705701) := rfl
  have hInt2 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86528108187 : Int) * (-86528108187 : Int) * (214579907329012267901401 : Int) = (7487113506421176426969 : Int) * 463227705701 * 463227705701 := rfl
  have hBridge6 : (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogY) = N3.frac (7487113506421176426969) (214579907329012267901401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P04LogY ^ 2) = (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogY) := pow_two q11EdgeS000G038082P04LogY
  have hBridge8 : (q11EdgeS000G038082P04LogY ^ 2) = N3.frac (7487113506421176426969) (214579907329012267901401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P04LogH0 = N3.frac (177229157123579375413155327932729573651867060364869652805827065738259120132719738575741447067337958797589025765202474412) (175148328271418541904639259331916358239102754994138879625394590629880299351043159228484841398154996773632643329656195385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P04LogH1 = N3.frac (833764113650574958336404497206645307113515303036109399017220334213989083947951849888283135512449) (2448714753187950777348089205843816393918278783906718638622118248812196237445208347290288167269155) := rfl
  have hInt19 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2448714753187950777348089205843816393918278783906718638622118248812196237445208347290288167269155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175148328271418541904639259331916358239102754994138879625394590629880299351043159228484841398154996773632643329656195385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7487113506421176426969 : Int) * (833764113650574958336404497206645307113515303036109399017220334213989083947951849888283135512449 : Int) * (175148328271418541904639259331916358239102754994138879625394590629880299351043159228484841398154996773632643329656195385 : Int) = (2080828852160833508516068600813215412764305370730773180432475108378820781676579347256605669182962023956382435546279027 : Int) * 214579907329012267901401 * 2448714753187950777348089205843816393918278783906718638622118248812196237445208347290288167269155 := rfl
  have hBridge23 : ((q11EdgeS000G038082P04LogY ^ 2) * q11EdgeS000G038082P04LogH1) = N3.frac (2080828852160833508516068600813215412764305370730773180432475108378820781676579347256605669182962023956382435546279027) (175148328271418541904639259331916358239102754994138879625394590629880299351043159228484841398154996773632643329656195385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175148328271418541904639259331916358239102754994138879625394590629880299351043159228484841398154996773632643329656195385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (175148328271418541904639259331916358239102754994138879625394590629880299351043159228484841398154996773632643329656195385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 175148328271418541904639259331916358239102754994138879625394590629880299351043159228484841398154996773632643329656195385 + (2080828852160833508516068600813215412764305370730773180432475108378820781676579347256605669182962023956382435546279027 : Int) * 1) * (175148328271418541904639259331916358239102754994138879625394590629880299351043159228484841398154996773632643329656195385 : Int) = (177229157123579375413155327932729573651867060364869652805827065738259120132719738575741447067337958797589025765202474412 : Int) * 1 * 175148328271418541904639259331916358239102754994138879625394590629880299351043159228484841398154996773632643329656195385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G038082P04LogY ^ 2) * q11EdgeS000G038082P04LogH1)) = N3.frac (177229157123579375413155327932729573651867060364869652805827065738259120132719738575741447067337958797589025765202474412) (175148328271418541904639259331916358239102754994138879625394590629880299351043159228484841398154996773632643329656195385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (175148328271418541904639259331916358239102754994138879625394590629880299351043159228484841398154996773632643329656195385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (175148328271418541904639259331916358239102754994138879625394590629880299351043159228484841398154996773632643329656195385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177229157123579375413155327932729573651867060364869652805827065738259120132719738575741447067337958797589025765202474412 : Int) * 175148328271418541904639259331916358239102754994138879625394590629880299351043159228484841398154996773632643329656195385 = (177229157123579375413155327932729573651867060364869652805827065738259120132719738575741447067337958797589025765202474412 : Int) * 175148328271418541904639259331916358239102754994138879625394590629880299351043159228484841398154996773632643329656195385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G038082P04LogY ^ 2) * q11EdgeS000G038082P04LogH1)) = q11EdgeS000G038082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P04LogY ^ 2) 0 5 q11EdgeS000G038082P04LogH1 q11EdgeS000G038082P04LogH0 q11EdgeS000G038082P04LogH1_exact hBridge32
theorem q11EdgeS000G038082P04LogP0_exact : (q11EdgeS000G038082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G038082P04LogP0 := by
  have hBridge1 : q11EdgeS000G038082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G038082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G038082P04LogP1_exact : (q11EdgeS000G038082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G038082P04LogP1 := by
  have hBridge1 : q11EdgeS000G038082P04LogP1 = N3.frac (7487113506421176426969) (214579907329012267901401) := rfl
  have hBridge2 : q11EdgeS000G038082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G038082P04LogY = N3.frac (-86528108187) (463227705701) := rfl
  have hInt4 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86528108187 : Int) * (-86528108187 : Int) * (214579907329012267901401 : Int) = (7487113506421176426969 : Int) * 463227705701 * 463227705701 := rfl
  have hBridge8 : (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogY) = N3.frac (7487113506421176426969) (214579907329012267901401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P04LogY ^ 2) = (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogY) := pow_two q11EdgeS000G038082P04LogY
  have hBridge10 : (q11EdgeS000G038082P04LogY ^ 2) = N3.frac (7487113506421176426969) (214579907329012267901401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7487113506421176426969 : Int) * (214579907329012267901401 : Int) = (7487113506421176426969 : Int) * 1 * 214579907329012267901401 := rfl
  have hBridge15 : (q11EdgeS000G038082P04LogP0 * (q11EdgeS000G038082P04LogY ^ 2)) = N3.frac (7487113506421176426969) (214579907329012267901401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7487113506421176426969 : Int) * 214579907329012267901401 = (7487113506421176426969 : Int) * 214579907329012267901401 := rfl
  have hBridge19 : (q11EdgeS000G038082P04LogP0 * (q11EdgeS000G038082P04LogY ^ 2)) = q11EdgeS000G038082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P04LogY ^ 2) 0 q11EdgeS000G038082P04LogP0 q11EdgeS000G038082P04LogP1 q11EdgeS000G038082P04LogP0_exact hBridge19
theorem q11EdgeS000G038082P04LogP2_exact : (q11EdgeS000G038082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G038082P04LogP2 := by
  have hBridge1 : q11EdgeS000G038082P04LogP2 = N3.frac (56056868658034403465714234669262373390526961) (46044536629327492804532495929037262784657762801) := rfl
  have hBridge2 : q11EdgeS000G038082P04LogP1 = N3.frac (7487113506421176426969) (214579907329012267901401) := rfl
  have hBridge3 : q11EdgeS000G038082P04LogY = N3.frac (-86528108187) (463227705701) := rfl
  have hInt4 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86528108187 : Int) * (-86528108187 : Int) * (214579907329012267901401 : Int) = (7487113506421176426969 : Int) * 463227705701 * 463227705701 := rfl
  have hBridge8 : (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogY) = N3.frac (7487113506421176426969) (214579907329012267901401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P04LogY ^ 2) = (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogY) := pow_two q11EdgeS000G038082P04LogY
  have hBridge10 : (q11EdgeS000G038082P04LogY ^ 2) = N3.frac (7487113506421176426969) (214579907329012267901401) := hBridge9.trans hBridge8
  have hInt11 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46044536629327492804532495929037262784657762801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7487113506421176426969 : Int) * (7487113506421176426969 : Int) * (46044536629327492804532495929037262784657762801 : Int) = (56056868658034403465714234669262373390526961 : Int) * 214579907329012267901401 * 214579907329012267901401 := rfl
  have hBridge15 : (q11EdgeS000G038082P04LogP1 * (q11EdgeS000G038082P04LogY ^ 2)) = N3.frac (56056868658034403465714234669262373390526961) (46044536629327492804532495929037262784657762801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46044536629327492804532495929037262784657762801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46044536629327492804532495929037262784657762801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56056868658034403465714234669262373390526961 : Int) * 46044536629327492804532495929037262784657762801 = (56056868658034403465714234669262373390526961 : Int) * 46044536629327492804532495929037262784657762801 := rfl
  have hBridge19 : (q11EdgeS000G038082P04LogP1 * (q11EdgeS000G038082P04LogY ^ 2)) = q11EdgeS000G038082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P04LogY ^ 2) 1 q11EdgeS000G038082P04LogP1 q11EdgeS000G038082P04LogP2 q11EdgeS000G038082P04LogP1_exact hBridge19
theorem q11EdgeS000G038082P04LogP3_exact : (q11EdgeS000G038082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G038082P04LogP3 := by
  have hBridge1 : q11EdgeS000G038082P04LogP3 = N3.frac (419704138457247309249263706295054630723431734035650153506042011209) (9880232402928404299423920610188550150145641087851740576658571913584201) := rfl
  have hBridge2 : q11EdgeS000G038082P04LogP2 = N3.frac (56056868658034403465714234669262373390526961) (46044536629327492804532495929037262784657762801) := rfl
  have hBridge3 : q11EdgeS000G038082P04LogY = N3.frac (-86528108187) (463227705701) := rfl
  have hInt4 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86528108187 : Int) * (-86528108187 : Int) * (214579907329012267901401 : Int) = (7487113506421176426969 : Int) * 463227705701 * 463227705701 := rfl
  have hBridge8 : (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogY) = N3.frac (7487113506421176426969) (214579907329012267901401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P04LogY ^ 2) = (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogY) := pow_two q11EdgeS000G038082P04LogY
  have hBridge10 : (q11EdgeS000G038082P04LogY ^ 2) = N3.frac (7487113506421176426969) (214579907329012267901401) := hBridge9.trans hBridge8
  have hInt11 : (46044536629327492804532495929037262784657762801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9880232402928404299423920610188550150145641087851740576658571913584201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56056868658034403465714234669262373390526961 : Int) * (7487113506421176426969 : Int) * (9880232402928404299423920610188550150145641087851740576658571913584201 : Int) = (419704138457247309249263706295054630723431734035650153506042011209 : Int) * 46044536629327492804532495929037262784657762801 * 214579907329012267901401 := rfl
  have hBridge15 : (q11EdgeS000G038082P04LogP2 * (q11EdgeS000G038082P04LogY ^ 2)) = N3.frac (419704138457247309249263706295054630723431734035650153506042011209) (9880232402928404299423920610188550150145641087851740576658571913584201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9880232402928404299423920610188550150145641087851740576658571913584201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9880232402928404299423920610188550150145641087851740576658571913584201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (419704138457247309249263706295054630723431734035650153506042011209 : Int) * 9880232402928404299423920610188550150145641087851740576658571913584201 = (419704138457247309249263706295054630723431734035650153506042011209 : Int) * 9880232402928404299423920610188550150145641087851740576658571913584201 := rfl
  have hBridge19 : (q11EdgeS000G038082P04LogP2 * (q11EdgeS000G038082P04LogY ^ 2)) = q11EdgeS000G038082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P04LogY ^ 2) 2 q11EdgeS000G038082P04LogP2 q11EdgeS000G038082P04LogP3 q11EdgeS000G038082P04LogP2_exact hBridge19
theorem q11EdgeS000G038082P04LogP4_exact : (q11EdgeS000G038082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G038082P04LogP4 := by
  have hBridge1 : q11EdgeS000G038082P04LogP4 = N3.frac (3142372523744119822081846901630115020308649628810068859173183433246878431188213267895521) (2120099353409481192509168143587719821574267345373782371101401081222680725060786447870379365601) := rfl
  have hBridge2 : q11EdgeS000G038082P04LogP3 = N3.frac (419704138457247309249263706295054630723431734035650153506042011209) (9880232402928404299423920610188550150145641087851740576658571913584201) := rfl
  have hBridge3 : q11EdgeS000G038082P04LogY = N3.frac (-86528108187) (463227705701) := rfl
  have hInt4 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86528108187 : Int) * (-86528108187 : Int) * (214579907329012267901401 : Int) = (7487113506421176426969 : Int) * 463227705701 * 463227705701 := rfl
  have hBridge8 : (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogY) = N3.frac (7487113506421176426969) (214579907329012267901401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P04LogY ^ 2) = (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogY) := pow_two q11EdgeS000G038082P04LogY
  have hBridge10 : (q11EdgeS000G038082P04LogY ^ 2) = N3.frac (7487113506421176426969) (214579907329012267901401) := hBridge9.trans hBridge8
  have hInt11 : (9880232402928404299423920610188550150145641087851740576658571913584201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2120099353409481192509168143587719821574267345373782371101401081222680725060786447870379365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (419704138457247309249263706295054630723431734035650153506042011209 : Int) * (7487113506421176426969 : Int) * (2120099353409481192509168143587719821574267345373782371101401081222680725060786447870379365601 : Int) = (3142372523744119822081846901630115020308649628810068859173183433246878431188213267895521 : Int) * 9880232402928404299423920610188550150145641087851740576658571913584201 * 214579907329012267901401 := rfl
  have hBridge15 : (q11EdgeS000G038082P04LogP3 * (q11EdgeS000G038082P04LogY ^ 2)) = N3.frac (3142372523744119822081846901630115020308649628810068859173183433246878431188213267895521) (2120099353409481192509168143587719821574267345373782371101401081222680725060786447870379365601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2120099353409481192509168143587719821574267345373782371101401081222680725060786447870379365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2120099353409481192509168143587719821574267345373782371101401081222680725060786447870379365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3142372523744119822081846901630115020308649628810068859173183433246878431188213267895521 : Int) * 2120099353409481192509168143587719821574267345373782371101401081222680725060786447870379365601 = (3142372523744119822081846901630115020308649628810068859173183433246878431188213267895521 : Int) * 2120099353409481192509168143587719821574267345373782371101401081222680725060786447870379365601 := rfl
  have hBridge19 : (q11EdgeS000G038082P04LogP3 * (q11EdgeS000G038082P04LogY ^ 2)) = q11EdgeS000G038082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P04LogY ^ 2) 3 q11EdgeS000G038082P04LogP3 q11EdgeS000G038082P04LogP4 q11EdgeS000G038082P04LogP3_exact hBridge19
theorem q11EdgeS000G038082P04LogP5_exact : (q11EdgeS000G038082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G038082P04LogP5 := by
  have hBridge1 : q11EdgeS000G038082P04LogP5 = N3.frac (23527299764731398439747420475307327849991409990387849186533086601315568372485507766189515273326020732778705849) (454930722782905303648413660602380151270396766218542544481544391246442335976735478515545042592610381230214657999107001) := rfl
  have hBridge2 : q11EdgeS000G038082P04LogP4 = N3.frac (3142372523744119822081846901630115020308649628810068859173183433246878431188213267895521) (2120099353409481192509168143587719821574267345373782371101401081222680725060786447870379365601) := rfl
  have hBridge3 : q11EdgeS000G038082P04LogY = N3.frac (-86528108187) (463227705701) := rfl
  have hInt4 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86528108187 : Int) * (-86528108187 : Int) * (214579907329012267901401 : Int) = (7487113506421176426969 : Int) * 463227705701 * 463227705701 := rfl
  have hBridge8 : (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogY) = N3.frac (7487113506421176426969) (214579907329012267901401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P04LogY ^ 2) = (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogY) := pow_two q11EdgeS000G038082P04LogY
  have hBridge10 : (q11EdgeS000G038082P04LogY ^ 2) = N3.frac (7487113506421176426969) (214579907329012267901401) := hBridge9.trans hBridge8
  have hInt11 : (2120099353409481192509168143587719821574267345373782371101401081222680725060786447870379365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (454930722782905303648413660602380151270396766218542544481544391246442335976735478515545042592610381230214657999107001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3142372523744119822081846901630115020308649628810068859173183433246878431188213267895521 : Int) * (7487113506421176426969 : Int) * (454930722782905303648413660602380151270396766218542544481544391246442335976735478515545042592610381230214657999107001 : Int) = (23527299764731398439747420475307327849991409990387849186533086601315568372485507766189515273326020732778705849 : Int) * 2120099353409481192509168143587719821574267345373782371101401081222680725060786447870379365601 * 214579907329012267901401 := rfl
  have hBridge15 : (q11EdgeS000G038082P04LogP4 * (q11EdgeS000G038082P04LogY ^ 2)) = N3.frac (23527299764731398439747420475307327849991409990387849186533086601315568372485507766189515273326020732778705849) (454930722782905303648413660602380151270396766218542544481544391246442335976735478515545042592610381230214657999107001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (454930722782905303648413660602380151270396766218542544481544391246442335976735478515545042592610381230214657999107001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (454930722782905303648413660602380151270396766218542544481544391246442335976735478515545042592610381230214657999107001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23527299764731398439747420475307327849991409990387849186533086601315568372485507766189515273326020732778705849 : Int) * 454930722782905303648413660602380151270396766218542544481544391246442335976735478515545042592610381230214657999107001 = (23527299764731398439747420475307327849991409990387849186533086601315568372485507766189515273326020732778705849 : Int) * 454930722782905303648413660602380151270396766218542544481544391246442335976735478515545042592610381230214657999107001 := rfl
  have hBridge19 : (q11EdgeS000G038082P04LogP4 * (q11EdgeS000G038082P04LogY ^ 2)) = q11EdgeS000G038082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P04LogY ^ 2) 4 q11EdgeS000G038082P04LogP4 q11EdgeS000G038082P04LogP5 q11EdgeS000G038082P04LogP4_exact hBridge19
theorem q11EdgeS000G038082P04LogP6_exact : (q11EdgeS000G038082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G038082P04LogP6 := by
  have hBridge1 : q11EdgeS000G038082P04LogP6 = N3.frac (176151563838140219771638403786193953833065039759058642699876910963474267936943822887462278609209932076552972316135647062449681641681) (97618992335876390087510595236509869880789071194197841648711774152014938498086197601881920431327980765011122817793950133841508309634316808401) := rfl
  have hBridge2 : q11EdgeS000G038082P04LogP5 = N3.frac (23527299764731398439747420475307327849991409990387849186533086601315568372485507766189515273326020732778705849) (454930722782905303648413660602380151270396766218542544481544391246442335976735478515545042592610381230214657999107001) := rfl
  have hBridge3 : q11EdgeS000G038082P04LogY = N3.frac (-86528108187) (463227705701) := rfl
  have hInt4 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86528108187 : Int) * (-86528108187 : Int) * (214579907329012267901401 : Int) = (7487113506421176426969 : Int) * 463227705701 * 463227705701 := rfl
  have hBridge8 : (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogY) = N3.frac (7487113506421176426969) (214579907329012267901401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P04LogY ^ 2) = (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogY) := pow_two q11EdgeS000G038082P04LogY
  have hBridge10 : (q11EdgeS000G038082P04LogY ^ 2) = N3.frac (7487113506421176426969) (214579907329012267901401) := hBridge9.trans hBridge8
  have hInt11 : (454930722782905303648413660602380151270396766218542544481544391246442335976735478515545042592610381230214657999107001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97618992335876390087510595236509869880789071194197841648711774152014938498086197601881920431327980765011122817793950133841508309634316808401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23527299764731398439747420475307327849991409990387849186533086601315568372485507766189515273326020732778705849 : Int) * (7487113506421176426969 : Int) * (97618992335876390087510595236509869880789071194197841648711774152014938498086197601881920431327980765011122817793950133841508309634316808401 : Int) = (176151563838140219771638403786193953833065039759058642699876910963474267936943822887462278609209932076552972316135647062449681641681 : Int) * 454930722782905303648413660602380151270396766218542544481544391246442335976735478515545042592610381230214657999107001 * 214579907329012267901401 := rfl
  have hBridge15 : (q11EdgeS000G038082P04LogP5 * (q11EdgeS000G038082P04LogY ^ 2)) = N3.frac (176151563838140219771638403786193953833065039759058642699876910963474267936943822887462278609209932076552972316135647062449681641681) (97618992335876390087510595236509869880789071194197841648711774152014938498086197601881920431327980765011122817793950133841508309634316808401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97618992335876390087510595236509869880789071194197841648711774152014938498086197601881920431327980765011122817793950133841508309634316808401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97618992335876390087510595236509869880789071194197841648711774152014938498086197601881920431327980765011122817793950133841508309634316808401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (176151563838140219771638403786193953833065039759058642699876910963474267936943822887462278609209932076552972316135647062449681641681 : Int) * 97618992335876390087510595236509869880789071194197841648711774152014938498086197601881920431327980765011122817793950133841508309634316808401 = (176151563838140219771638403786193953833065039759058642699876910963474267936943822887462278609209932076552972316135647062449681641681 : Int) * 97618992335876390087510595236509869880789071194197841648711774152014938498086197601881920431327980765011122817793950133841508309634316808401 := rfl
  have hBridge19 : (q11EdgeS000G038082P04LogP5 * (q11EdgeS000G038082P04LogY ^ 2)) = q11EdgeS000G038082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P04LogY ^ 2) 5 q11EdgeS000G038082P04LogP5 q11EdgeS000G038082P04LogP6 q11EdgeS000G038082P04LogP5_exact hBridge19
def q11EdgeS000G038082P04LogPositive : QI := ⟨((1108602611827 : Rat) / 1099511627776), ((1108602613365 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G038082P04LogPositive_exact : logPos q11EdgeS000G038082P04LogArgument q11EdgeS000G038082P04LogK = q11EdgeS000G038082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G038082P04LogArgument q11EdgeS000G038082P04LogK q11EdgeS000G038082P04LogDown q11EdgeS000G038082P04LogUp q11EdgeS000G038082P04LogY q11EdgeS000G038082P04LogH0 q11EdgeS000G038082P04LogP6 q11EdgeS000G038082P04LogPositive
    q11EdgeS000G038082P04LogDown_exact q11EdgeS000G038082P04LogUp_exact q11EdgeS000G038082P04LogY_exact q11EdgeS000G038082P04LogH0_exact q11EdgeS000G038082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P04LogDown = N3.frac (188349798757) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G038082P04LogUp = N3.frac (753399195029) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G038082P04LogY = N3.frac (-86528108187) (463227705701) := rfl
  have hBridge7 : q11EdgeS000G038082P04LogH0 = N3.frac (177229157123579375413155327932729573651867060364869652805827065738259120132719738575741447067337958797589025765202474412) (175148328271418541904639259331916358239102754994138879625394590629880299351043159228484841398154996773632643329656195385) := rfl
  have hBridge8 : q11EdgeS000G038082P04LogP6 = N3.frac (176151563838140219771638403786193953833065039759058642699876910963474267936943822887462278609209932076552972316135647062449681641681) (97618992335876390087510595236509869880789071194197841648711774152014938498086197601881920431327980765011122817793950133841508309634316808401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (188349798757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188349798756 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G038082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (463227705701 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 463227705700 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-86528108187 : Int) * 1 < (0 : Int) * 463227705701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86528108186 rfl
  have hBridge16 : q11EdgeS000G038082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G038082P04LogY) = N3.frac (86528108187) (463227705701) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-86528108187) (463227705701))
  have hInt18 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (175148328271418541904639259331916358239102754994138879625394590629880299351043159228484841398154996773632643329656195385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (81133558262534806379196770828375568670730777580723272911034150554295563524642801850441858327324204209838906620996680801314134389885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-86528108187 : Int) * (177229157123579375413155327932729573651867060364869652805827065738259120132719738575741447067337958797589025765202474412 : Int) * (81133558262534806379196770828375568670730777580723272911034150554295563524642801850441858327324204209838906620996680801314134389885 : Int) = (-15335303681479897924431392038398687607163137673793101012135732448212846171883403338032113225582552772929531656175370165881635211044 : Int) * 463227705701 * 175148328271418541904639259331916358239102754994138879625394590629880299351043159228484841398154996773632643329656195385 := rfl
  have hBridge22 : (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogH0) = N3.frac (-15335303681479897924431392038398687607163137673793101012135732448212846171883403338032113225582552772929531656175370165881635211044) (81133558262534806379196770828375568670730777580723272911034150554295563524642801850441858327324204209838906620996680801314134389885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (81133558262534806379196770828375568670730777580723272911034150554295563524642801850441858327324204209838906620996680801314134389885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (81133558262534806379196770828375568670730777580723272911034150554295563524642801850441858327324204209838906620996680801314134389885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15335303681479897924431392038398687607163137673793101012135732448212846171883403338032113225582552772929531656175370165881635211044 : Int) * (81133558262534806379196770828375568670730777580723272911034150554295563524642801850441858327324204209838906620996680801314134389885 : Int) = (-30670607362959795848862784076797375214326275347586202024271464896425692343766806676064226451165105545859063312350740331763270422088 : Int) * 1 * 81133558262534806379196770828375568670730777580723272911034150554295563524642801850441858327324204209838906620996680801314134389885 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogH0)) = N3.frac (-30670607362959795848862784076797375214326275347586202024271464896425692343766806676064226451165105545859063312350740331763270422088) (81133558262534806379196770828375568670730777580723272911034150554295563524642801850441858327324204209838906620996680801314134389885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (97618992335876390087510595236509869880789071194197841648711774152014938498086197601881920431327980765011122817793950133841508309634316808401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45219821852591522971371631645937326495519963824803014410018858342663154766747088094454690201315896854421161238632621778657403771833231289452176032394101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86528108187 : Int) * (176151563838140219771638403786193953833065039759058642699876910963474267936943822887462278609209932076552972316135647062449681641681 : Int) * (45219821852591522971371631645937326495519963824803014410018858342663154766747088094454690201315896854421161238632621778657403771833231289452176032394101 : Int) = (15242061573095833893276284237055780854232735098079282648812327123430867861438500400947702769379252897314897154607001234786894798335081336542347 : Int) * 463227705701 * 97618992335876390087510595236509869880789071194197841648711774152014938498086197601881920431327980765011122817793950133841508309634316808401 := rfl
  have hBridge32 : ((-q11EdgeS000G038082P04LogY) * q11EdgeS000G038082P04LogP6) = N3.frac (15242061573095833893276284237055780854232735098079282648812327123430867861438500400947702769379252897314897154607001234786894798335081336542347) (45219821852591522971371631645937326495519963824803014410018858342663154766747088094454690201315896854421161238632621778657403771833231289452176032394101) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (463227705701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-86528108187 : Int) * (-86528108187 : Int) * (214579907329012267901401 : Int) = (7487113506421176426969 : Int) * 463227705701 * 463227705701 := rfl
  have hBridge37 : (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogY) = N3.frac (7487113506421176426969) (214579907329012267901401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G038082P04LogY ^ 2) = (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogY) := pow_two q11EdgeS000G038082P04LogY
  have hBridge39 : (q11EdgeS000G038082P04LogY ^ 2) = N3.frac (7487113506421176426969) (214579907329012267901401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 214579907329012267901401 - (7487113506421176426969 : Int) * 1) * (214579907329012267901401 : Int) = (207092793822591091474432 : Int) * 1 * 214579907329012267901401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G038082P04LogY ^ 2)) = N3.frac (207092793822591091474432) (214579907329012267901401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (45219821852591522971371631645937326495519963824803014410018858342663154766747088094454690201315896854421161238632621778657403771833231289452176032394101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (214579907329012267901401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (43642013645081305348480528535006142463559608437671411533103752360591163777327788609155463061535061058098133074897794945892720714085924431766724471160832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (207092793822591091474432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (15242061573095833893276284237055780854232735098079282648812327123430867861438500400947702769379252897314897154607001234786894798335081336542347 : Int) * 214579907329012267901401 * (43642013645081305348480528535006142463559608437671411533103752360591163777327788609155463061535061058098133074897794945892720714085924431766724471160832 : Int) = (15242061573095833893276284237055780854232735098079282648812327123430867861438500400947702769379252897314897154607001234786894798335081336542347 : Int) * 45219821852591522971371631645937326495519963824803014410018858342663154766747088094454690201315896854421161238632621778657403771833231289452176032394101 * (207092793822591091474432 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G038082P04LogY) * q11EdgeS000G038082P04LogP6) / ((1 : Rat) - (q11EdgeS000G038082P04LogY ^ 2))) = N3.frac (15242061573095833893276284237055780854232735098079282648812327123430867861438500400947702769379252897314897154607001234786894798335081336542347) (43642013645081305348480528535006142463559608437671411533103752360591163777327788609155463061535061058098133074897794945892720714085924431766724471160832) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (43642013645081305348480528535006142463559608437671411533103752360591163777327788609155463061535061058098133074897794945892720714085924431766724471160832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (21821006822540652674240264267503071231779804218835705766551876180295581888663894304577731530767530529049066537448897472946360357042962215883362235580416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (15242061573095833893276284237055780854232735098079282648812327123430867861438500400947702769379252897314897154607001234786894798335081336542347 : Int) * (21821006822540652674240264267503071231779804218835705766551876180295581888663894304577731530767530529049066537448897472946360357042962215883362235580416 : Int) = (15242061573095833893276284237055780854232735098079282648812327123430867861438500400947702769379252897314897154607001234786894798335081336542347 : Int) * 1 * 43642013645081305348480528535006142463559608437671411533103752360591163777327788609155463061535061058098133074897794945892720714085924431766724471160832 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G038082P04LogY) * q11EdgeS000G038082P04LogP6) / ((1 : Rat) - (q11EdgeS000G038082P04LogY ^ 2)))) = N3.frac (15242061573095833893276284237055780854232735098079282648812327123430867861438500400947702769379252897314897154607001234786894798335081336542347) (21821006822540652674240264267503071231779804218835705766551876180295581888663894304577731530767530529049066537448897472946360357042962215883362235580416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G038082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G038082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G038082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G038082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((753399195029 : Int) * 274877906944 - (188349798757 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G038082P04LogUp - q11EdgeS000G038082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753399195028 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (188349798757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (753399195028 : Int) = (1 : Int) * 1099511627776 * (188349798757 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G038082P04LogUp - q11EdgeS000G038082P04LogDown) / q11EdgeS000G038082P04LogDown) = N3.frac (1) (753399195028) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (81133558262534806379196770828375568670730777580723272911034150554295563524642801850441858327324204209838906620996680801314134389885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (21821006822540652674240264267503071231779804218835705766551876180295581888663894304577731530767530529049066537448897472946360357042962215883362235580416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8401087626678151279582501742988682424235224624251746720122472329413799027135599307262426639345499253683890616917825527084348737461540453115094460698460160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-30670607362959795848862784076797375214326275347586202024271464896425692343766806676064226451165105545859063312350740331763270422088 : Int) * 21821006822540652674240264267503071231779804218835705766551876180295581888663894304577731530767530529049066537448897472946360357042962215883362235580416 - (15242061573095833893276284237055780854232735098079282648812327123430867861438500400947702769379252897314897154607001234786894798335081336542347 : Int) * 81133558262534806379196770828375568670730777580723272911034150554295563524642801850441858327324204209838906620996680801314134389885) * (8401087626678151279582501742988682424235224624251746720122472329413799027135599307262426639345499253683890616917825527084348737461540453115094460698460160 : Int) = (-3175830889383732333607720487459842158967301135695010198405130350292817008784662143887675417586860095763616606214268898323834813439219406907261480018830603 : Int) * 81133558262534806379196770828375568670730777580723272911034150554295563524642801850441858327324204209838906620996680801314134389885 * 21821006822540652674240264267503071231779804218835705766551876180295581888663894304577731530767530529049066537448897472946360357042962215883362235580416 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082P04LogY) * q11EdgeS000G038082P04LogP6) / ((1 : Rat) - (q11EdgeS000G038082P04LogY ^ 2))))) = N3.frac (-3175830889383732333607720487459842158967301135695010198405130350292817008784662143887675417586860095763616606214268898323834813439219406907261480018830603) (8401087626678151279582501742988682424235224624251746720122472329413799027135599307262426639345499253683890616917825527084348737461540453115094460698460160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G038082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8401087626678151279582501742988682424235224624251746720122472329413799027135599307262426639345499253683890616917825527084348737461540453115094460698460160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (801190149944129112203836607264393083976290190148520156872031434003238585198936396337740577635335851066960393611700585087237237688211484252461858816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3175830889383732333607720487459842158967301135695010198405130350292817008784662143887675417586860095763616606214268898323834813439219406907261480018830603 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 8401087626678151279582501742988682424235224624251746720122472329413799027135599307262426639345499253683890616917825527084348737461540453115094460698460160) * (801190149944129112203836607264393083976290190148520156872031434003238585198936396337740577635335851066960393611700585087237237688211484252461858816000000000000000000000 : Int) = (807814551806857446825365070130753961152515149590815594051688700469301226231018736262123788747133282716343714791924536755952333910843694254847482493274142848077930493669 : Int) * 8401087626678151279582501742988682424235224624251746720122472329413799027135599307262426639345499253683890616917825527084348737461540453115094460698460160 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082P04LogY) * q11EdgeS000G038082P04LogP6) / ((1 : Rat) - (q11EdgeS000G038082P04LogY ^ 2))))) + ((q11EdgeS000G038082P04LogK : Rat) * L2.lo)) = N3.frac (807814551806857446825365070130753961152515149590815594051688700469301226231018736262123788747133282716343714791924536755952333910843694254847482493274142848077930493669) (801190149944129112203836607264393083976290190148520156872031434003238585198936396337740577635335851066960393611700585087237237688211484252461858816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (81133558262534806379196770828375568670730777580723272911034150554295563524642801850441858327324204209838906620996680801314134389885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (21821006822540652674240264267503071231779804218835705766551876180295581888663894304577731530767530529049066537448897472946360357042962215883362235580416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (8401087626678151279582501742988682424235224624251746720122472329413799027135599307262426639345499253683890616917825527084348737461540453115094460698460160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-30670607362959795848862784076797375214326275347586202024271464896425692343766806676064226451165105545859063312350740331763270422088 : Int) * 21821006822540652674240264267503071231779804218835705766551876180295581888663894304577731530767530529049066537448897472946360357042962215883362235580416 + (15242061573095833893276284237055780854232735098079282648812327123430867861438500400947702769379252897314897154607001234786894798335081336542347 : Int) * 81133558262534806379196770828375568670730777580723272911034150554295563524642801850441858327324204209838906620996680801314134389885) * (8401087626678151279582501742988682424235224624251746720122472329413799027135599307262426639345499253683890616917825527084348737461540453115094460698460160 : Int) = (-3175830877647344922323928389637103296434349877935804172884082710707325123742893890580030108857128963341591875281798089276443862653310412189248850881223413 : Int) * 81133558262534806379196770828375568670730777580723272911034150554295563524642801850441858327324204209838906620996680801314134389885 * 21821006822540652674240264267503071231779804218835705766551876180295581888663894304577731530767530529049066537448897472946360357042962215883362235580416 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082P04LogY) * q11EdgeS000G038082P04LogP6) / ((1 : Rat) - (q11EdgeS000G038082P04LogY ^ 2))))) = N3.frac (-3175830877647344922323928389637103296434349877935804172884082710707325123742893890580030108857128963341591875281798089276443862653310412189248850881223413) (8401087626678151279582501742988682424235224624251746720122472329413799027135599307262426639345499253683890616917825527084348737461540453115094460698460160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8401087626678151279582501742988682424235224624251746720122472329413799027135599307262426639345499253683890616917825527084348737461540453115094460698460160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753399195028 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (8401087626678151279582501742988682424235224624251746720122472329413799027135599307262426639345499253683890616917825527084348737461540453115094460698460160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3175830877647344922323928389637103296434349877935804172884082710707325123742893890580030108857128963341591875281798089276443862653310412189248850881223413 : Int) * 753399195028 + (1 : Int) * 8401087626678151279582501742988682424235224624251746720122472329413799027135599307262426639345499253683890616917825527084348737461540453115094460698460160) * (8401087626678151279582501742988682424235224624251746720122472329413799027135599307262426639345499253683890616917825527084348737461540453115094460698460160 : Int) = (-3175830877636194010984866067222372342659736121255926064655927304077597943129459019615030706488186369272301548233142613264745347102392163196381491258792693 : Int) * 8401087626678151279582501742988682424235224624251746720122472329413799027135599307262426639345499253683890616917825527084348737461540453115094460698460160 * 753399195028 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082P04LogY) * q11EdgeS000G038082P04LogP6) / ((1 : Rat) - (q11EdgeS000G038082P04LogY ^ 2))))) + ((q11EdgeS000G038082P04LogUp - q11EdgeS000G038082P04LogDown) / q11EdgeS000G038082P04LogDown)) = N3.frac (-3175830877636194010984866067222372342659736121255926064655927304077597943129459019615030706488186369272301548233142613264745347102392163196381491258792693) (8401087626678151279582501742988682424235224624251746720122472329413799027135599307262426639345499253683890616917825527084348737461540453115094460698460160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G038082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8401087626678151279582501742988682424235224624251746720122472329413799027135599307262426639345499253683890616917825527084348737461540453115094460698460160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (801190149944129112203836607264393083976290190148520156872031434003238585198936396337740577635335851066960393611700585087237237688211484252461858816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3175830877636194010984866067222372342659736121255926064655927304077597943129459019615030706488186369272301548233142613264745347102392163196381491258792693 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 8401087626678151279582501742988682424235224624251746720122472329413799027135599307262426639345499253683890616917825527084348737461540453115094460698460160) * (801190149944129112203836607264393083976290190148520156872031434003238585198936396337740577635335851066960393611700585087237237688211484252461858816000000000000000000000 : Int) = (807814552927190004755324996305950238662846305169911577423201446847601183420144566810550637077911874359280412871969977769904326667750479720569441248286749555291350305051 : Int) * 8401087626678151279582501742988682424235224624251746720122472329413799027135599307262426639345499253683890616917825527084348737461540453115094460698460160 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082P04LogY) * q11EdgeS000G038082P04LogP6) / ((1 : Rat) - (q11EdgeS000G038082P04LogY ^ 2))))) + ((q11EdgeS000G038082P04LogUp - q11EdgeS000G038082P04LogDown) / q11EdgeS000G038082P04LogDown)) + ((q11EdgeS000G038082P04LogK : Rat) * L2.hi)) = N3.frac (807814552927190004755324996305950238662846305169911577423201446847601183420144566810550637077911874359280412871969977769904326667750479720569441248286749555291350305051) (801190149944129112203836607264393083976290190148520156872031434003238585198936396337740577635335851066960393611700585087237237688211484252461858816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (801190149944129112203836607264393083976290190148520156872031434003238585198936396337740577635335851066960393611700585087237237688211484252461858816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1108602611827 : Int) * 801190149944129112203836607264393083976290190148520156872031434003238585198936396337740577635335851066960393611700585087237237688211484252461858816000000000000000000000 ≤ (807814551806857446825365070130753961152515149590815594051688700469301226231018736262123788747133282716343714791924536755952333910843694254847482493274142848077930493669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170421404064509041657070550851153782369883207926855791393012442375086767851722801679879273911307706080402253476644770653983397037117516678589957869314029995389452550144 rfl
  have hInt115 : (807814551806857446825365070130753961152515149590815594051688700469301226231018736262123788747133282716343714791924536755952333910843694254847482493274142848077930493669 : Int) * 1099511627776 < ((1108602611827 : Int)+1) * 801190149944129112203836607264393083976290190148520156872031434003238585198936396337740577635335851066960393611700585087237237688211484252461858816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 630768745879620070546766056413239301606406982221664365479018991628151817347213594657861303724028144986558140135055814433253840651093967573871900946685970004610547449855 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082P04LogY) * q11EdgeS000G038082P04LogP6) / ((1 : Rat) - (q11EdgeS000G038082P04LogY ^ 2))))) + ((q11EdgeS000G038082P04LogK : Rat) * L2.lo))) = N3.frac (1108602611827) 1099511627776 := root129_rdn_cert (1108602611827 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (801190149944129112203836607264393083976290190148520156872031434003238585198936396337740577635335851066960393611700585087237237688211484252461858816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1108602613365 : Int)-1) * 801190149944129112203836607264393083976290190148520156872031434003238585198936396337740577635335851066960393611700585087237237688211484252461858816000000000000000000000 < (807814552927190004755324996305950238662846305169911577423201446847601183420144566810550637077911874359280412871969977769904326667750479720569441248286749555291350305051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 559835359958119011699054027159013238390789545006782997017532992004236749875232434808449227178223695079694065590992974435890624371635342395758557726436687839659164696575 rfl
  have hInt119 : (807814552927190004755324996305950238662846305169911577423201446847601183420144566810550637077911874359280412871969977769904326667750479720569441248286749555291350305051 : Int) * 1099511627776 ≤ (1108602613365 : Int) * 801190149944129112203836607264393083976290190148520156872031434003238585198936396337740577635335851066960393611700585087237237688211484252461858816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 241354789986010100504782580105379845585500645141737159854498441999001835323703961529291350457112155987266328020707610651346613316576141856703301089563312160340835303424 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082P04LogY) * q11EdgeS000G038082P04LogP6) / ((1 : Rat) - (q11EdgeS000G038082P04LogY ^ 2))))) + ((q11EdgeS000G038082P04LogUp - q11EdgeS000G038082P04LogDown) / q11EdgeS000G038082P04LogDown)) + ((q11EdgeS000G038082P04LogK : Rat) * L2.hi))) = N3.frac (1108602613365) 1099511627776 := root129_rup_cert (1108602613365 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G038082P04LogPositive.lo = N3.frac (1108602611827) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G038082P04LogPositive.hi = N3.frac (1108602613365) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1108602611827 : Int) * 1099511627776 = (1108602611827 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082P04LogY) * q11EdgeS000G038082P04LogP6) / ((1 : Rat) - (q11EdgeS000G038082P04LogY ^ 2))))) + ((q11EdgeS000G038082P04LogK : Rat) * L2.lo))) = q11EdgeS000G038082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1108602613365 : Int) * 1099511627776 = (1108602613365 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G038082P04LogY * q11EdgeS000G038082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082P04LogY) * q11EdgeS000G038082P04LogP6) / ((1 : Rat) - (q11EdgeS000G038082P04LogY ^ 2))))) + ((q11EdgeS000G038082P04LogUp - q11EdgeS000G038082P04LogDown) / q11EdgeS000G038082P04LogDown)) + ((q11EdgeS000G038082P04LogK : Rat) * L2.hi))) = q11EdgeS000G038082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G038082P04LogValue : QI := ⟨((1108602611827 : Rat) / 1099511627776), ((1108602613365 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G038082P04LogValue_exact : logI q11EdgeS000G038082P04LogArgument = q11EdgeS000G038082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G038082P04LogArgument q11EdgeS000G038082P04LogK q11EdgeS000G038082P04LogPositive q11EdgeS000G038082P04LogValue q11EdgeS000G038082P04LogK_exact q11EdgeS000G038082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P04LogArgument = N3.frac (268128422563143758918308170574753435172681) (97826729936379579405966631294842025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97826729936379579405966631294842025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97826729936379579405966631294842024999999 rfl
  have hInt7 : (0 : Int) * 97826729936379579405966631294842025000000 < (268128422563143758918308170574753435172681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268128422563143758918308170574753435172680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G038082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G038082P04LogPositive.lo = N3.frac (1108602611827) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G038082P04LogPositive.hi = N3.frac (1108602613365) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G038082P04LogValue.lo = N3.frac (1108602611827) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G038082P04LogValue.hi = N3.frac (1108602613365) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1108602611827 : Int) * 1099511627776 = (1108602611827 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G038082P04LogPositive.lo = q11EdgeS000G038082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1108602613365 : Int) * 1099511627776 = (1108602613365 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G038082P04LogPositive.hi = q11EdgeS000G038082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G038082P04AtanMagnitude : Rat := ((517379561407756159459 : Rat) / 21137928012500000000)
def q11EdgeS000G038082P04AtanReduced : Rat := ((21137928012500000000 : Rat) / 517379561407756159459)
def q11EdgeS000G038082P04AtanRatio : Rat := ((21137928012500000000 : Rat) / 517379561407756159459)
def q11EdgeS000G038082P04AtanDown : Rat := ((5615170991 : Rat) / 137438953472)
def q11EdgeS000G038082P04AtanUp : Rat := ((44921367929 : Rat) / 1099511627776)
def q11EdgeS000G038082P04AtanIndex : Nat := 0
theorem q11EdgeS000G038082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G038082P04AtanArgument = q11EdgeS000G038082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G038082P04AtanArgument = N3.frac (517379561407756159459) (21137928012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt5 : (0 : Int) * 21137928012500000000 ≤ (517379561407756159459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517379561407756159459 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G038082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G038082P04AtanMagnitude = N3.frac (517379561407756159459) (21137928012500000000) := rfl
  have hInt8 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (517379561407756159459 : Int) * 21137928012500000000 = (517379561407756159459 : Int) * 21137928012500000000 := rfl
  have hBridge11 : q11EdgeS000G038082P04AtanArgument = q11EdgeS000G038082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G038082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G038082P04AtanMagnitude = q11EdgeS000G038082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G038082P04AtanMagnitude = N3.frac (517379561407756159459) (21137928012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt5 : (1 : Int) * 21137928012500000000 < (517379561407756159459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 496241633395256159458 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G038082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (517379561407756159459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (517379561407756159459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 21137928012500000000 * (517379561407756159459 : Int) = (21137928012500000000 : Int) * 1 * (517379561407756159459 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G038082P04AtanMagnitude) = N3.frac (21137928012500000000) (517379561407756159459) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G038082P04AtanReduced = N3.frac (21137928012500000000) (517379561407756159459) := rfl
  have hInt14 : (517379561407756159459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (517379561407756159459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (21137928012500000000 : Int) * 517379561407756159459 = (21137928012500000000 : Int) * 517379561407756159459 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G038082P04AtanMagnitude) = q11EdgeS000G038082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G038082P04AtanIndex_exact : atIdx q11EdgeS000G038082P04AtanReduced = q11EdgeS000G038082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G038082P04AtanReduced = N3.frac (21137928012500000000) (517379561407756159459) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (517379561407756159459 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517379561407756159458 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (21137928012500000000 : Int) * 8 < (1 : Int) * 517379561407756159459 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 348276137307756159458 rfl
  have hBridge13 : q11EdgeS000G038082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G038082P04AtanIndex]
theorem q11EdgeS000G038082P04AtanRatio_exact : (q11EdgeS000G038082P04AtanReduced - (q11EdgeS000G038082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G038082P04AtanReduced * ((q11EdgeS000G038082P04AtanIndex : Rat) / 4)) = q11EdgeS000G038082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G038082P04AtanReduced = N3.frac (21137928012500000000) (517379561407756159459) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G038082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G038082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G038082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G038082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (517379561407756159459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (517379561407756159459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((21137928012500000000 : Int) * 1 - (0 : Int) * 517379561407756159459) * (517379561407756159459 : Int) = (21137928012500000000 : Int) * 517379561407756159459 * 1 := rfl
  have hBridge16 : (q11EdgeS000G038082P04AtanReduced - ((q11EdgeS000G038082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (21137928012500000000) (517379561407756159459) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (517379561407756159459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21137928012500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 517379561407756159459 * 1 := rfl
  have hBridge22 : (q11EdgeS000G038082P04AtanReduced * ((q11EdgeS000G038082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G038082P04AtanReduced * ((q11EdgeS000G038082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (517379561407756159459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (517379561407756159459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (21137928012500000000 : Int) * 1 * (517379561407756159459 : Int) = (21137928012500000000 : Int) * 517379561407756159459 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G038082P04AtanReduced - ((q11EdgeS000G038082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G038082P04AtanReduced * ((q11EdgeS000G038082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (21137928012500000000) (517379561407756159459) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G038082P04AtanRatio = N3.frac (21137928012500000000) (517379561407756159459) := rfl
  have hInt35 : (517379561407756159459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (517379561407756159459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (21137928012500000000 : Int) * 517379561407756159459 = (21137928012500000000 : Int) * 517379561407756159459 := rfl
  have hBridge38 : ((q11EdgeS000G038082P04AtanReduced - ((q11EdgeS000G038082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G038082P04AtanReduced * ((q11EdgeS000G038082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G038082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G038082P04AtanDown_exact : rdn q11EdgeS000G038082P04AtanRatio = q11EdgeS000G038082P04AtanDown := by
  have hBridge1 : q11EdgeS000G038082P04AtanRatio = N3.frac (21137928012500000000) (517379561407756159459) := rfl
  have hInt2 : 0 < (517379561407756159459 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (44921367928 : Int) * 517379561407756159459 ≤ (21137928012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 410699403234023569048 rfl
  have hInt4 : (21137928012500000000 : Int) * 1099511627776 < ((44921367928 : Int)+1) * 517379561407756159459 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106680158173732590410 rfl
  have hBridge5 : (rdn q11EdgeS000G038082P04AtanRatio) = N3.frac (44921367928) 1099511627776 := root129_rdn_cert (44921367928 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G038082P04AtanDown = N3.frac (5615170991) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44921367928 : Int) * 137438953472 = (5615170991 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G038082P04AtanRatio) = q11EdgeS000G038082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G038082P04AtanUp_exact : rup q11EdgeS000G038082P04AtanRatio = q11EdgeS000G038082P04AtanUp := by
  have hBridge1 : q11EdgeS000G038082P04AtanRatio = N3.frac (21137928012500000000) (517379561407756159459) := rfl
  have hInt2 : 0 < (517379561407756159459 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((44921367929 : Int)-1) * 517379561407756159459 < (21137928012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 410699403234023569047 rfl
  have hInt4 : (21137928012500000000 : Int) * 1099511627776 ≤ (44921367929 : Int) * 517379561407756159459 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106680158173732590411 rfl
  have hBridge5 : (rup q11EdgeS000G038082P04AtanRatio) = N3.frac (44921367929) 1099511627776 := root129_rup_cert (44921367929 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G038082P04AtanUp = N3.frac (44921367929) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44921367929 : Int) * 1099511627776 = (44921367929 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G038082P04AtanRatio) = q11EdgeS000G038082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G038082P04AtanH0 : Rat := ((8328373026798344064325448930734381072928005780762562147107236741649122031765420276809073395405098891354180954821477 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS000G038082P04AtanH1 : Rat := ((146901438560932796182980975001152311633616435856592714974162959700908380756522370671466797243 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS000G038082P04AtanH2 : Rat := ((4665249065886012011436361827810865634586853730354828566384310032592677 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS000G038082P04AtanH3 : Rat := ((35278582780366794620508856932621635041794740479 : Rat) / (693 * 2 ^ 148))
def q11EdgeS000G038082P04AtanH4 : Rat := ((207500353938940878103895 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G038082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G038082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G038082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G038082P04AtanP1 : Rat := ((31530145258167922081 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G038082P04AtanP2 : Rat := ((994150060001169101775939481621287370561 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G038082P04AtanP3 : Rat := ((31345695800253217175718428802939528692233110778901621257441 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G038082P04AtanP4 : Rat := ((988334341800328125201394051219305978290808703831132632437912034500601329454721 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G038082P04AtanP5 : Rat := ((31162325360600130179061641324308456142638759445336646424151525578256249698183551834856421345594401 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G038082P04AtanP6 : Rat := ((982552645202012177122874150359880042013575924573753105781403216297826732164471565899969996544723740490065489997868481 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G038082P04AtanH6_exact : hsum (-q11EdgeS000G038082P04AtanDown ^ 2) 6 0 = q11EdgeS000G038082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G038082P04AtanDown = N3.frac (5615170991) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5615170991 : Int) * (5615170991 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31530145258167922081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanDown) = N3.frac (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P04AtanDown ^ 2) = (q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanDown) := pow_two q11EdgeS000G038082P04AtanDown
  have hBridge8 : (q11EdgeS000G038082P04AtanDown ^ 2) = N3.frac (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P04AtanDown ^ 2)) = N3.frac (-31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G038082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G038082P04AtanH5_exact : hsum (-q11EdgeS000G038082P04AtanDown ^ 2) 5 1 = q11EdgeS000G038082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G038082P04AtanDown = N3.frac (5615170991) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5615170991 : Int) * (5615170991 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31530145258167922081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanDown) = N3.frac (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P04AtanDown ^ 2) = (q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanDown) := pow_two q11EdgeS000G038082P04AtanDown
  have hBridge8 : (q11EdgeS000G038082P04AtanDown ^ 2) = N3.frac (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P04AtanDown ^ 2)) = N3.frac (-31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-31530145258167922081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P04AtanDown ^ 2)) * q11EdgeS000G038082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G038082P04AtanDown ^ 2)) * q11EdgeS000G038082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G038082P04AtanDown ^ 2)) * q11EdgeS000G038082P04AtanH6)) = q11EdgeS000G038082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P04AtanDown ^ 2) 5 0 q11EdgeS000G038082P04AtanH6 q11EdgeS000G038082P04AtanH5 q11EdgeS000G038082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_59edf139a1df1656 : q11EdgeS000G038082P04AtanH4 = N3.frac (207500353938940878103895) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G038082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P04AtanH4_exact : hsum (-q11EdgeS000G038082P04AtanDown ^ 2) 4 2 = q11EdgeS000G038082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G038082P04AtanDown = N3.frac (5615170991) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5615170991 : Int) * (5615170991 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31530145258167922081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanDown) = N3.frac (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P04AtanDown ^ 2) = (q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanDown) := pow_two q11EdgeS000G038082P04AtanDown
  have hBridge8 : (q11EdgeS000G038082P04AtanDown ^ 2) = N3.frac (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P04AtanDown ^ 2)) = N3.frac (-31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P04AtanH4 = N3.frac (207500353938940878103895) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_59edf139a1df1656
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-31530145258167922081 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-31530145258167922081 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P04AtanDown ^ 2)) * q11EdgeS000G038082P04AtanH5) = N3.frac (-31530145258167922081) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-31530145258167922081 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207500353938940878103895 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G038082P04AtanDown ^ 2)) * q11EdgeS000G038082P04AtanH5)) = N3.frac (207500353938940878103895) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207500353938940878103895 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207500353938940878103895 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G038082P04AtanDown ^ 2)) * q11EdgeS000G038082P04AtanH5)) = q11EdgeS000G038082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P04AtanDown ^ 2) 4 1 q11EdgeS000G038082P04AtanH5 q11EdgeS000G038082P04AtanH4 q11EdgeS000G038082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fbbab2e0b886986a : q11EdgeS000G038082P04AtanH3 = N3.frac (35278582780366794620508856932621635041794740479) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G038082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P04AtanH3_exact : hsum (-q11EdgeS000G038082P04AtanDown ^ 2) 3 3 = q11EdgeS000G038082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G038082P04AtanDown = N3.frac (5615170991) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5615170991 : Int) * (5615170991 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31530145258167922081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanDown) = N3.frac (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P04AtanDown ^ 2) = (q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanDown) := pow_two q11EdgeS000G038082P04AtanDown
  have hBridge8 : (q11EdgeS000G038082P04AtanDown ^ 2) = N3.frac (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P04AtanDown ^ 2)) = N3.frac (-31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P04AtanH3 = N3.frac (35278582780366794620508856932621635041794740479) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_fbbab2e0b886986a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P04AtanH4 = N3.frac (207500353938940878103895) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_59edf139a1df1656
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-31530145258167922081 : Int) * (207500353938940878103895 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-6542516300816062240531544464767083382605495 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P04AtanDown ^ 2)) * q11EdgeS000G038082P04AtanH4) = N3.frac (-6542516300816062240531544464767083382605495) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-6542516300816062240531544464767083382605495 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35278582780366794620508856932621635041794740479 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G038082P04AtanDown ^ 2)) * q11EdgeS000G038082P04AtanH4)) = N3.frac (35278582780366794620508856932621635041794740479) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35278582780366794620508856932621635041794740479 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35278582780366794620508856932621635041794740479 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G038082P04AtanDown ^ 2)) * q11EdgeS000G038082P04AtanH4)) = q11EdgeS000G038082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P04AtanDown ^ 2) 3 2 q11EdgeS000G038082P04AtanH4 q11EdgeS000G038082P04AtanH3 q11EdgeS000G038082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1eca2a1c7aab17f5 : q11EdgeS000G038082P04AtanH2 = N3.frac (4665249065886012011436361827810865634586853730354828566384310032592677) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G038082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P04AtanH2_exact : hsum (-q11EdgeS000G038082P04AtanDown ^ 2) 2 4 = q11EdgeS000G038082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G038082P04AtanDown = N3.frac (5615170991) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5615170991 : Int) * (5615170991 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31530145258167922081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanDown) = N3.frac (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P04AtanDown ^ 2) = (q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanDown) := pow_two q11EdgeS000G038082P04AtanDown
  have hBridge8 : (q11EdgeS000G038082P04AtanDown ^ 2) = N3.frac (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P04AtanDown ^ 2)) = N3.frac (-31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P04AtanH2 = N3.frac (4665249065886012011436361827810865634586853730354828566384310032592677) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1eca2a1c7aab17f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P04AtanH3 = N3.frac (35278582780366794620508856932621635041794740479) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_fbbab2e0b886986a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-31530145258167922081 : Int) * (35278582780366794620508856932621635041794740479 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-1112338839567266597939707203057075924156308170065123193378088616799 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P04AtanDown ^ 2)) * q11EdgeS000G038082P04AtanH3) = N3.frac (-1112338839567266597939707203057075924156308170065123193378088616799) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-1112338839567266597939707203057075924156308170065123193378088616799 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4665249065886012011436361827810865634586853730354828566384310032592677 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G038082P04AtanDown ^ 2)) * q11EdgeS000G038082P04AtanH3)) = N3.frac (4665249065886012011436361827810865634586853730354828566384310032592677) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4665249065886012011436361827810865634586853730354828566384310032592677 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4665249065886012011436361827810865634586853730354828566384310032592677 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G038082P04AtanDown ^ 2)) * q11EdgeS000G038082P04AtanH3)) = q11EdgeS000G038082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P04AtanDown ^ 2) 2 3 q11EdgeS000G038082P04AtanH3 q11EdgeS000G038082P04AtanH2 q11EdgeS000G038082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_862c21043a3d5193 : q11EdgeS000G038082P04AtanH1 = N3.frac (146901438560932796182980975001152311633616435856592714974162959700908380756522370671466797243) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G038082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P04AtanH1_exact : hsum (-q11EdgeS000G038082P04AtanDown ^ 2) 1 5 = q11EdgeS000G038082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G038082P04AtanDown = N3.frac (5615170991) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5615170991 : Int) * (5615170991 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31530145258167922081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanDown) = N3.frac (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P04AtanDown ^ 2) = (q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanDown) := pow_two q11EdgeS000G038082P04AtanDown
  have hBridge8 : (q11EdgeS000G038082P04AtanDown ^ 2) = N3.frac (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P04AtanDown ^ 2)) = N3.frac (-31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P04AtanH1 = N3.frac (146901438560932796182980975001152311633616435856592714974162959700908380756522370671466797243) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_862c21043a3d5193
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P04AtanH2 = N3.frac (4665249065886012011436361827810865634586853730354828566384310032592677) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1eca2a1c7aab17f5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-31530145258167922081 : Int) * (4665249065886012011436361827810865634586853730354828566384310032592677 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-147095980712918169522448130899674367286438811167058118633428986861019320143497806147200837 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P04AtanDown ^ 2)) * q11EdgeS000G038082P04AtanH2) = N3.frac (-147095980712918169522448130899674367286438811167058118633428986861019320143497806147200837) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-147095980712918169522448130899674367286438811167058118633428986861019320143497806147200837 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146901438560932796182980975001152311633616435856592714974162959700908380756522370671466797243 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G038082P04AtanDown ^ 2)) * q11EdgeS000G038082P04AtanH2)) = N3.frac (146901438560932796182980975001152311633616435856592714974162959700908380756522370671466797243) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146901438560932796182980975001152311633616435856592714974162959700908380756522370671466797243 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146901438560932796182980975001152311633616435856592714974162959700908380756522370671466797243 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G038082P04AtanDown ^ 2)) * q11EdgeS000G038082P04AtanH2)) = q11EdgeS000G038082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P04AtanDown ^ 2) 1 4 q11EdgeS000G038082P04AtanH2 q11EdgeS000G038082P04AtanH1 q11EdgeS000G038082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_79a7983705f78c47 : q11EdgeS000G038082P04AtanH0 = N3.frac (8328373026798344064325448930734381072928005780762562147107236741649122031765420276809073395405098891354180954821477) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G038082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P04AtanH0_exact : hsum (-q11EdgeS000G038082P04AtanDown ^ 2) 0 6 = q11EdgeS000G038082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G038082P04AtanDown = N3.frac (5615170991) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5615170991 : Int) * (5615170991 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31530145258167922081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanDown) = N3.frac (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P04AtanDown ^ 2) = (q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanDown) := pow_two q11EdgeS000G038082P04AtanDown
  have hBridge8 : (q11EdgeS000G038082P04AtanDown ^ 2) = N3.frac (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P04AtanDown ^ 2)) = N3.frac (-31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P04AtanH0 = N3.frac (8328373026798344064325448930734381072928005780762562147107236741649122031765420276809073395405098891354180954821477) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_79a7983705f78c47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P04AtanH1 = N3.frac (146901438560932796182980975001152311633616435856592714974162959700908380756522370671466797243) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_862c21043a3d5193
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-31530145258167922081 : Int) * (146901438560932796182980975001152311633616435856592714974162959700908380756522370671466797243 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-4631823696460041542890543569672994125296011971982085341544791902600742785228817951084842703802029995609449622683 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P04AtanDown ^ 2)) * q11EdgeS000G038082P04AtanH1) = N3.frac (-4631823696460041542890543569672994125296011971982085341544791902600742785228817951084842703802029995609449622683) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-4631823696460041542890543569672994125296011971982085341544791902600742785228817951084842703802029995609449622683 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8328373026798344064325448930734381072928005780762562147107236741649122031765420276809073395405098891354180954821477 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G038082P04AtanDown ^ 2)) * q11EdgeS000G038082P04AtanH1)) = N3.frac (8328373026798344064325448930734381072928005780762562147107236741649122031765420276809073395405098891354180954821477) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8328373026798344064325448930734381072928005780762562147107236741649122031765420276809073395405098891354180954821477 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8328373026798344064325448930734381072928005780762562147107236741649122031765420276809073395405098891354180954821477 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G038082P04AtanDown ^ 2)) * q11EdgeS000G038082P04AtanH1)) = q11EdgeS000G038082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P04AtanDown ^ 2) 0 5 q11EdgeS000G038082P04AtanH1 q11EdgeS000G038082P04AtanH0 q11EdgeS000G038082P04AtanH1_exact hBridge33
theorem q11EdgeS000G038082P04AtanP0_exact : (q11EdgeS000G038082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G038082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G038082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G038082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_34b47593e5c30fb3 : q11EdgeS000G038082P04AtanP1 = N3.frac (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G038082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P04AtanP1_exact : (q11EdgeS000G038082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G038082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G038082P04AtanP1 = N3.frac (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_34b47593e5c30fb3
  have hBridge2 : q11EdgeS000G038082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G038082P04AtanDown = N3.frac (5615170991) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5615170991 : Int) * (5615170991 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31530145258167922081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanDown) = N3.frac (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P04AtanDown ^ 2) = (q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanDown) := pow_two q11EdgeS000G038082P04AtanDown
  have hBridge10 : (q11EdgeS000G038082P04AtanDown ^ 2) = N3.frac (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (31530145258167922081 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31530145258167922081 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P04AtanP0 * (q11EdgeS000G038082P04AtanDown ^ 2)) = N3.frac (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31530145258167922081 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (31530145258167922081 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P04AtanP0 * (q11EdgeS000G038082P04AtanDown ^ 2)) = q11EdgeS000G038082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P04AtanDown ^ 2) 0 q11EdgeS000G038082P04AtanP0 q11EdgeS000G038082P04AtanP1 q11EdgeS000G038082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0e061f3659116d05 : q11EdgeS000G038082P04AtanP2 = N3.frac (994150060001169101775939481621287370561) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G038082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P04AtanP2_exact : (q11EdgeS000G038082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G038082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G038082P04AtanP2 = N3.frac (994150060001169101775939481621287370561) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_0e061f3659116d05
  have hBridge2 : q11EdgeS000G038082P04AtanP1 = N3.frac (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_34b47593e5c30fb3
  have hBridge3 : q11EdgeS000G038082P04AtanDown = N3.frac (5615170991) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5615170991 : Int) * (5615170991 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31530145258167922081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanDown) = N3.frac (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P04AtanDown ^ 2) = (q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanDown) := pow_two q11EdgeS000G038082P04AtanDown
  have hBridge10 : (q11EdgeS000G038082P04AtanDown ^ 2) = N3.frac (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31530145258167922081 : Int) * (31530145258167922081 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (994150060001169101775939481621287370561 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P04AtanP1 * (q11EdgeS000G038082P04AtanDown ^ 2)) = N3.frac (994150060001169101775939481621287370561) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (994150060001169101775939481621287370561 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (994150060001169101775939481621287370561 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P04AtanP1 * (q11EdgeS000G038082P04AtanDown ^ 2)) = q11EdgeS000G038082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P04AtanDown ^ 2) 1 q11EdgeS000G038082P04AtanP1 q11EdgeS000G038082P04AtanP2 q11EdgeS000G038082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_220c5b901d2e0cb9 : q11EdgeS000G038082P04AtanP3 = N3.frac (31345695800253217175718428802939528692233110778901621257441) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G038082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P04AtanP3_exact : (q11EdgeS000G038082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G038082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G038082P04AtanP3 = N3.frac (31345695800253217175718428802939528692233110778901621257441) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_220c5b901d2e0cb9
  have hBridge2 : q11EdgeS000G038082P04AtanP2 = N3.frac (994150060001169101775939481621287370561) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_0e061f3659116d05
  have hBridge3 : q11EdgeS000G038082P04AtanDown = N3.frac (5615170991) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5615170991 : Int) * (5615170991 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31530145258167922081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanDown) = N3.frac (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P04AtanDown ^ 2) = (q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanDown) := pow_two q11EdgeS000G038082P04AtanDown
  have hBridge10 : (q11EdgeS000G038082P04AtanDown ^ 2) = N3.frac (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (994150060001169101775939481621287370561 : Int) * (31530145258167922081 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (31345695800253217175718428802939528692233110778901621257441 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P04AtanP2 * (q11EdgeS000G038082P04AtanDown ^ 2)) = N3.frac (31345695800253217175718428802939528692233110778901621257441) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31345695800253217175718428802939528692233110778901621257441 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (31345695800253217175718428802939528692233110778901621257441 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P04AtanP2 * (q11EdgeS000G038082P04AtanDown ^ 2)) = q11EdgeS000G038082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P04AtanDown ^ 2) 2 q11EdgeS000G038082P04AtanP2 q11EdgeS000G038082P04AtanP3 q11EdgeS000G038082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_564ee574df8ccb85 : q11EdgeS000G038082P04AtanP4 = N3.frac (988334341800328125201394051219305978290808703831132632437912034500601329454721) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G038082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P04AtanP4_exact : (q11EdgeS000G038082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G038082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G038082P04AtanP4 = N3.frac (988334341800328125201394051219305978290808703831132632437912034500601329454721) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_564ee574df8ccb85
  have hBridge2 : q11EdgeS000G038082P04AtanP3 = N3.frac (31345695800253217175718428802939528692233110778901621257441) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_220c5b901d2e0cb9
  have hBridge3 : q11EdgeS000G038082P04AtanDown = N3.frac (5615170991) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5615170991 : Int) * (5615170991 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31530145258167922081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanDown) = N3.frac (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P04AtanDown ^ 2) = (q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanDown) := pow_two q11EdgeS000G038082P04AtanDown
  have hBridge10 : (q11EdgeS000G038082P04AtanDown ^ 2) = N3.frac (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31345695800253217175718428802939528692233110778901621257441 : Int) * (31530145258167922081 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (988334341800328125201394051219305978290808703831132632437912034500601329454721 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P04AtanP3 * (q11EdgeS000G038082P04AtanDown ^ 2)) = N3.frac (988334341800328125201394051219305978290808703831132632437912034500601329454721) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (988334341800328125201394051219305978290808703831132632437912034500601329454721 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (988334341800328125201394051219305978290808703831132632437912034500601329454721 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P04AtanP3 * (q11EdgeS000G038082P04AtanDown ^ 2)) = q11EdgeS000G038082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P04AtanDown ^ 2) 3 q11EdgeS000G038082P04AtanP3 q11EdgeS000G038082P04AtanP4 q11EdgeS000G038082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3619a13b4405ee35 : q11EdgeS000G038082P04AtanP5 = N3.frac (31162325360600130179061641324308456142638759445336646424151525578256249698183551834856421345594401) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G038082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P04AtanP5_exact : (q11EdgeS000G038082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G038082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G038082P04AtanP5 = N3.frac (31162325360600130179061641324308456142638759445336646424151525578256249698183551834856421345594401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3619a13b4405ee35
  have hBridge2 : q11EdgeS000G038082P04AtanP4 = N3.frac (988334341800328125201394051219305978290808703831132632437912034500601329454721) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_564ee574df8ccb85
  have hBridge3 : q11EdgeS000G038082P04AtanDown = N3.frac (5615170991) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5615170991 : Int) * (5615170991 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31530145258167922081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanDown) = N3.frac (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P04AtanDown ^ 2) = (q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanDown) := pow_two q11EdgeS000G038082P04AtanDown
  have hBridge10 : (q11EdgeS000G038082P04AtanDown ^ 2) = N3.frac (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (988334341800328125201394051219305978290808703831132632437912034500601329454721 : Int) * (31530145258167922081 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (31162325360600130179061641324308456142638759445336646424151525578256249698183551834856421345594401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P04AtanP4 * (q11EdgeS000G038082P04AtanDown ^ 2)) = N3.frac (31162325360600130179061641324308456142638759445336646424151525578256249698183551834856421345594401) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31162325360600130179061641324308456142638759445336646424151525578256249698183551834856421345594401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (31162325360600130179061641324308456142638759445336646424151525578256249698183551834856421345594401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P04AtanP4 * (q11EdgeS000G038082P04AtanDown ^ 2)) = q11EdgeS000G038082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P04AtanDown ^ 2) 4 q11EdgeS000G038082P04AtanP4 q11EdgeS000G038082P04AtanP5 q11EdgeS000G038082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_30ef9296ae0f450b : q11EdgeS000G038082P04AtanP6 = N3.frac (982552645202012177122874150359880042013575924573753105781403216297826732164471565899969996544723740490065489997868481) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G038082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P04AtanP6_exact : (q11EdgeS000G038082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G038082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G038082P04AtanP6 = N3.frac (982552645202012177122874150359880042013575924573753105781403216297826732164471565899969996544723740490065489997868481) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_30ef9296ae0f450b
  have hBridge2 : q11EdgeS000G038082P04AtanP5 = N3.frac (31162325360600130179061641324308456142638759445336646424151525578256249698183551834856421345594401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3619a13b4405ee35
  have hBridge3 : q11EdgeS000G038082P04AtanDown = N3.frac (5615170991) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5615170991 : Int) * (5615170991 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31530145258167922081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanDown) = N3.frac (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P04AtanDown ^ 2) = (q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanDown) := pow_two q11EdgeS000G038082P04AtanDown
  have hBridge10 : (q11EdgeS000G038082P04AtanDown ^ 2) = N3.frac (31530145258167922081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31162325360600130179061641324308456142638759445336646424151525578256249698183551834856421345594401 : Int) * (31530145258167922081 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (982552645202012177122874150359880042013575924573753105781403216297826732164471565899969996544723740490065489997868481 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P04AtanP5 * (q11EdgeS000G038082P04AtanDown ^ 2)) = N3.frac (982552645202012177122874150359880042013575924573753105781403216297826732164471565899969996544723740490065489997868481) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (982552645202012177122874150359880042013575924573753105781403216297826732164471565899969996544723740490065489997868481 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (982552645202012177122874150359880042013575924573753105781403216297826732164471565899969996544723740490065489997868481 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P04AtanP5 * (q11EdgeS000G038082P04AtanDown ^ 2)) = q11EdgeS000G038082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P04AtanDown ^ 2) 5 q11EdgeS000G038082P04AtanP5 q11EdgeS000G038082P04AtanP6 q11EdgeS000G038082P04AtanP5_exact hBridge19
def q11EdgeS000G038082P04AtanSeries : QI := ⟨((11483814962535438189960638976714837818745782256402514574118102543498598788605257017481584378623117451944922916837513458741097785832156297036507400729 : Rat) / (45045 * 2 ^ 481)), ((11483814962791222996444027144018816211444798704602199728556239260030697281641485771796187926264173784615731361170826151559480033429880315846884570599 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G038082P04AtanShifted : QI := ⟨((11483814962535438189960638976714837818745782256402514574118102543498598788605257017481584378623117451944922916837513458741097785832156297036507400729 : Rat) / (45045 * 2 ^ 481)), ((11483814962791222996444027144018816211444798704602199728556239260030697281641485771796187926264173784615731361170826151559480033429880315846884570599 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G038082P04AtanPositive : QI := ⟨((8207022016191079622417238721950367015067180819317610712008628241076192255621199919324229256799796798793182668163099182229542765956664365623011919598354904498950389 : Rat) / (859165191650390625 * 2 ^ 481)), ((8207022016195958330453462701934532532746869404987319286625300618660564485158033415547256528974487422195854488392787114267417489175989653100383740248736668112006923 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS000G038082P04AtanValue : QI := ⟨((105138276711 : Rat) / 68719476736), ((841106213689 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_276dfc11b37e538c : q11EdgeS000G038082P04AtanSeries.lo = N3.frac (11483814962535438189960638976714837818745782256402514574118102543498598788605257017481584378623117451944922916837513458741097785832156297036507400729) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G038082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0444616e6b75ab35 : q11EdgeS000G038082P04AtanSeries.hi = N3.frac (11483814962791222996444027144018816211444798704602199728556239260030697281641485771796187926264173784615731361170826151559480033429880315846884570599) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G038082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P04AtanSeries_exact : atser q11EdgeS000G038082P04AtanRatio = q11EdgeS000G038082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G038082P04AtanRatio q11EdgeS000G038082P04AtanDown q11EdgeS000G038082P04AtanUp q11EdgeS000G038082P04AtanH0 q11EdgeS000G038082P04AtanP6 q11EdgeS000G038082P04AtanSeries
    q11EdgeS000G038082P04AtanDown_exact q11EdgeS000G038082P04AtanUp_exact q11EdgeS000G038082P04AtanH0_exact q11EdgeS000G038082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P04AtanDown = N3.frac (5615170991) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G038082P04AtanUp = N3.frac (44921367929) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G038082P04AtanH0 = N3.frac (8328373026798344064325448930734381072928005780762562147107236741649122031765420276809073395405098891354180954821477) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_79a7983705f78c47
  have hBridge7 : q11EdgeS000G038082P04AtanP6 = N3.frac (982552645202012177122874150359880042013575924573753105781403216297826732164471565899969996544723740490065489997868481) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_30ef9296ae0f450b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (5615170991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5615170991 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G038082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (5615170991 : Int) * (8328373026798344064325448930734381072928005780762562147107236741649122031765420276809073395405098891354180954821477 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (46765238622304927196837298818911664927044793491618244827271230317877511533388168455261498975468583988218257604078239234173707 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanH0) = N3.frac (46765238622304927196837298818911664927044793491618244827271230317877511533388168455261498975468583988218257604078239234173707) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5615170991 : Int) * (982552645202012177122874150359880042013575924573753105781403216297826732164471565899969996544723740490065489997868481 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (5517201110468654111809116771644570622154492759842542479579889727429655082794267377685856332368302981708827863126231746344434671 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanP6) = N3.frac (5517201110468654111809116771644570622154492759842542479579889727429655082794267377685856332368302981708827863126231746344434671) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5517201110468654111809116771644570622154492759842542479579889727429655082794267377685856332368302981708827863126231746344434671 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (5517201110468654111809116771644570622154492759842542479579889727429655082794267377685856332368302981708827863126231746344434671 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanP6) / (13 : Rat)) = N3.frac (5517201110468654111809116771644570622154492759842542479579889727429655082794267377685856332368302981708827863126231746344434671) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((46765238622304927196837298818911664927044793491618244827271230317877511533388168455261498975468583988218257604078239234173707 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (5517201110468654111809116771644570622154492759842542479579889727429655082794267377685856332368302981708827863126231746344434671 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (11483814962535438189960638976714837818745782256402514574118102543498598788605257017481584378623117451944922916837513458741097785832156297036507400729 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanH0) - ((q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanP6) / (13 : Rat))) = N3.frac (11483814962535438189960638976714837818745782256402514574118102543498598788605257017481584378623117451944922916837513458741097785832156297036507400729) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((46765238622304927196837298818911664927044793491618244827271230317877511533388168455261498975468583988218257604078239234173707 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (5517201110468654111809116771644570622154492759842542479579889727429655082794267377685856332368302981708827863126231746344434671 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (11483814962535438228194842672262610813582961483899388985648737369207418172093892828569094102387390379307907300149853121983274877296942299203439670759 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanH0) + ((q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanP6) / (13 : Rat))) = N3.frac (11483814962535438228194842672262610813582961483899388985648737369207418172093892828569094102387390379307907300149853121983274877296942299203439670759) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((44921367929 : Int) * 137438953472 - (5615170991 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G038082P04AtanUp - q11EdgeS000G038082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((11483814962535438228194842672262610813582961483899388985648737369207418172093892828569094102387390379307907300149853121983274877296942299203439670759 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (11483814962791222996444027144018816211444798704602199728556239260030697281641485771796187926264173784615731361170826151559480033429880315846884570599 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanH0) + ((q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G038082P04AtanUp - q11EdgeS000G038082P04AtanDown)) = N3.frac (11483814962791222996444027144018816211444798704602199728556239260030697281641485771796187926264173784615731361170826151559480033429880315846884570599) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G038082P04AtanSeries.lo = N3.frac (11483814962535438189960638976714837818745782256402514574118102543498598788605257017481584378623117451944922916837513458741097785832156297036507400729) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_276dfc11b37e538c
  have hBridge52 : q11EdgeS000G038082P04AtanSeries.hi = N3.frac (11483814962791222996444027144018816211444798704602199728556239260030697281641485771796187926264173784615731361170826151559480033429880315846884570599) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0444616e6b75ab35
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (11483814962535438189960638976714837818745782256402514574118102543498598788605257017481584378623117451944922916837513458741097785832156297036507400729 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (11483814962535438189960638976714837818745782256402514574118102543498598788605257017481584378623117451944922916837513458741097785832156297036507400729 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanH0) - ((q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanP6) / (13 : Rat))) = q11EdgeS000G038082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (11483814962791222996444027144018816211444798704602199728556239260030697281641485771796187926264173784615731361170826151559480033429880315846884570599 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (11483814962791222996444027144018816211444798704602199728556239260030697281641485771796187926264173784615731361170826151559480033429880315846884570599 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanH0) + ((q11EdgeS000G038082P04AtanDown * q11EdgeS000G038082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G038082P04AtanUp - q11EdgeS000G038082P04AtanDown)) = q11EdgeS000G038082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_340fbb5badb9b175 : q11EdgeS000G038082P04AtanShifted.lo = N3.frac (11483814962535438189960638976714837818745782256402514574118102543498598788605257017481584378623117451944922916837513458741097785832156297036507400729) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G038082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d9b750f49ffd9f57 : q11EdgeS000G038082P04AtanShifted.hi = N3.frac (11483814962791222996444027144018816211444798704602199728556239260030697281641485771796187926264173784615731361170826151559480033429880315846884570599) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G038082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P04AtanShifted_exact : atanS q11EdgeS000G038082P04AtanReduced = q11EdgeS000G038082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G038082P04AtanReduced q11EdgeS000G038082P04AtanRatio q11EdgeS000G038082P04AtanIndex q11EdgeS000G038082P04AtanSeries q11EdgeS000G038082P04AtanShifted
    q11EdgeS000G038082P04AtanIndex_exact q11EdgeS000G038082P04AtanRatio_exact q11EdgeS000G038082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P04AtanSeries.lo = N3.frac (11483814962535438189960638976714837818745782256402514574118102543498598788605257017481584378623117451944922916837513458741097785832156297036507400729) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_276dfc11b37e538c
  have hBridge5 : q11EdgeS000G038082P04AtanSeries.hi = N3.frac (11483814962791222996444027144018816211444798704602199728556239260030697281641485771796187926264173784615731361170826151559480033429880315846884570599) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0444616e6b75ab35
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (11483814962535438189960638976714837818745782256402514574118102543498598788605257017481584378623117451944922916837513458741097785832156297036507400729 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (11483814962535438189960638976714837818745782256402514574118102543498598788605257017481584378623117451944922916837513458741097785832156297036507400729 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G038082P04AtanSeries.lo) = N3.frac (11483814962535438189960638976714837818745782256402514574118102543498598788605257017481584378623117451944922916837513458741097785832156297036507400729) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (11483814962791222996444027144018816211444798704602199728556239260030697281641485771796187926264173784615731361170826151559480033429880315846884570599 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (11483814962791222996444027144018816211444798704602199728556239260030697281641485771796187926264173784615731361170826151559480033429880315846884570599 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G038082P04AtanSeries.hi) = N3.frac (11483814962791222996444027144018816211444798704602199728556239260030697281641485771796187926264173784615731361170826151559480033429880315846884570599) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G038082P04AtanShifted.lo = N3.frac (11483814962535438189960638976714837818745782256402514574118102543498598788605257017481584378623117451944922916837513458741097785832156297036507400729) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_340fbb5badb9b175
  have hBridge17 : q11EdgeS000G038082P04AtanShifted.hi = N3.frac (11483814962791222996444027144018816211444798704602199728556239260030697281641485771796187926264173784615731361170826151559480033429880315846884570599) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d9b750f49ffd9f57
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (11483814962535438189960638976714837818745782256402514574118102543498598788605257017481584378623117451944922916837513458741097785832156297036507400729 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (11483814962535438189960638976714837818745782256402514574118102543498598788605257017481584378623117451944922916837513458741097785832156297036507400729 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G038082P04AtanSeries.lo) = q11EdgeS000G038082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (11483814962791222996444027144018816211444798704602199728556239260030697281641485771796187926264173784615731361170826151559480033429880315846884570599 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (11483814962791222996444027144018816211444798704602199728556239260030697281641485771796187926264173784615731361170826151559480033429880315846884570599 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G038082P04AtanSeries.hi) = q11EdgeS000G038082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G038082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b044867d4d4c092e : q11EdgeS000G038082P04AtanPositive.lo = N3.frac (8207022016191079622417238721950367015067180819317610712008628241076192255621199919324229256799796798793182668163099182229542765956664365623011919598354904498950389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G038082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_66e74f7c8eb9ce9f : q11EdgeS000G038082P04AtanPositive.hi = N3.frac (8207022016195958330453462701934532532746869404987319286625300618660564485158033415547256528974487422195854488392787114267417489175989653100383740248736668112006923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G038082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P04AtanPositive_exact : atanP q11EdgeS000G038082P04AtanMagnitude = q11EdgeS000G038082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G038082P04AtanMagnitude q11EdgeS000G038082P04AtanReduced q11EdgeS000G038082P04AtanShifted q11EdgeS000G038082P04AtanPositive
    q11EdgeS000G038082P04AtanReduced_exact q11EdgeS000G038082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P04AtanMagnitude = N3.frac (517379561407756159459) (21137928012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt7 : (1 : Int) * 21137928012500000000 < (517379561407756159459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 496241633395256159458 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G038082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G038082P04AtanShifted.lo = N3.frac (11483814962535438189960638976714837818745782256402514574118102543498598788605257017481584378623117451944922916837513458741097785832156297036507400729) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_340fbb5badb9b175
  have hBridge24 : q11EdgeS000G038082P04AtanShifted.hi = N3.frac (11483814962791222996444027144018816211444798704602199728556239260030697281641485771796187926264173784615731361170826151559480033429880315846884570599) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d9b750f49ffd9f57
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (11483814962791222996444027144018816211444798704602199728556239260030697281641485771796187926264173784615731361170826151559480033429880315846884570599 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8207022016191079622417238721950367015067180819317610712008628241076192255621199919324229256799796798793182668163099182229542765956664365623011919598354904498950389 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G038082P04AtanShifted.hi) = N3.frac (8207022016191079622417238721950367015067180819317610712008628241076192255621199919324229256799796798793182668163099182229542765956664365623011919598354904498950389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (11483814962535438189960638976714837818745782256402514574118102543498598788605257017481584378623117451944922916837513458741097785832156297036507400729 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8207022016195958330453462701934532532746869404987319286625300618660564485158033415547256528974487422195854488392787114267417489175989653100383740248736668112006923 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G038082P04AtanShifted.lo) = N3.frac (8207022016195958330453462701934532532746869404987319286625300618660564485158033415547256528974487422195854488392787114267417489175989653100383740248736668112006923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G038082P04AtanPositive.lo = N3.frac (8207022016191079622417238721950367015067180819317610712008628241076192255621199919324229256799796798793182668163099182229542765956664365623011919598354904498950389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b044867d4d4c092e
  have hBridge46 : q11EdgeS000G038082P04AtanPositive.hi = N3.frac (8207022016195958330453462701934532532746869404987319286625300618660564485158033415547256528974487422195854488392787114267417489175989653100383740248736668112006923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_66e74f7c8eb9ce9f
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8207022016191079622417238721950367015067180819317610712008628241076192255621199919324229256799796798793182668163099182229542765956664365623011919598354904498950389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8207022016191079622417238721950367015067180819317610712008628241076192255621199919324229256799796798793182668163099182229542765956664365623011919598354904498950389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G038082P04AtanShifted.hi) = q11EdgeS000G038082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8207022016195958330453462701934532532746869404987319286625300618660564485158033415547256528974487422195854488392787114267417489175989653100383740248736668112006923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8207022016195958330453462701934532532746869404987319286625300618660564485158033415547256528974487422195854488392787114267417489175989653100383740248736668112006923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G038082P04AtanShifted.lo) = q11EdgeS000G038082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G038082P04AtanValue_exact : atanI q11EdgeS000G038082P04AtanArgument = q11EdgeS000G038082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G038082P04AtanArgument q11EdgeS000G038082P04AtanMagnitude q11EdgeS000G038082P04AtanPositive q11EdgeS000G038082P04AtanValue
    q11EdgeS000G038082P04AtanMagnitude_exact q11EdgeS000G038082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P04AtanArgument = N3.frac (517379561407756159459) (21137928012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt7 : (0 : Int) * 21137928012500000000 ≤ (517379561407756159459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517379561407756159459 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G038082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G038082P04AtanPositive.lo = N3.frac (8207022016191079622417238721950367015067180819317610712008628241076192255621199919324229256799796798793182668163099182229542765956664365623011919598354904498950389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b044867d4d4c092e
  have hBridge10 : q11EdgeS000G038082P04AtanPositive.hi = N3.frac (8207022016195958330453462701934532532746869404987319286625300618660564485158033415547256528974487422195854488392787114267417489175989653100383740248736668112006923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_66e74f7c8eb9ce9f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1682212427376 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8207022016191079622417238721950367015067180819317610712008628241076192255621199919324229256799796798793182668163099182229542765956664365623011919598354904498950389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4417680936824041161807539126266950214861809686830192383278738204159766564008349087254031467576673829341692141387486456042893267638384022482680377393967892858404864 rfl
  have hInt13 : (8207022016191079622417238721950367015067180819317610712008628241076192255621199919324229256799796798793182668163099182229542765956664365623011919598354904498950389 : Int) * 1099511627776 < ((1682212427376 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 946514446209095971317157499100526295851599864269341670159476107299769796737513582054409252504464622840864167830491499902139007159953563409876422606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS000G038082P04AtanPositive.lo) = N3.frac (1682212427376) 1099511627776 := root129_rdn_cert (1682212427376 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1682212427378 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8207022016195958330453462701934532532746869404987319286625300618660564485158033415547256528974487422195854488392787114267417489175989653100383740248736668112006923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4417681768143384633597913549903577106616902108052859436129728769834334184124350381180669514171428345428160187636406310543670887524285726284107483411404597911093247 rfl
  have hInt17 : (8207022016195958330453462701934532532746869404987319286625300618660564485158033415547256528974487422195854488392787114267417489175989653100383740248736668112006923 : Int) * 1099511627776 ≤ (1682212427378 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 946513614889752499526783075463899404096507443046674617308485541625202176621512288127771205909710106754396121581571645401361387274051859608449316588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS000G038082P04AtanPositive.hi) = N3.frac (1682212427378) 1099511627776 := root129_rup_cert (1682212427378 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G038082P04AtanValue.lo = N3.frac (105138276711) (68719476736) := rfl
  have hBridge20 : q11EdgeS000G038082P04AtanValue.hi = N3.frac (841106213689) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1682212427376 : Int) * 68719476736 = (105138276711 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G038082P04AtanPositive.lo) = q11EdgeS000G038082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1682212427378 : Int) * 549755813888 = (841106213689 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G038082P04AtanPositive.hi) = q11EdgeS000G038082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G038082P04 : EV := ⟨⟨((-197045835713 : Rat) / 274877906944), ((-788183341579 : Rat) / 1099511627776)⟩, ⟨((1108602611827 : Rat) / 2199023255552), ((1108602613365 : Rat) / 2199023255552)⟩, ⟨((105138276711 : Rat) / 68719476736), ((841106213689 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G038082P04AtU_exact : edge q11EdgeS000G038082P04U q11EdgeS000G038082Y = q11EdgeS000G038082P04 := by
  refine q11Edge082_exact q11EdgeS000G038082P04U q11EdgeS000G038082Y q11EdgeS000G038082P04LogArgument q11EdgeS000G038082P04AtanArgument q11EdgeS000G038082P04LogValue q11EdgeS000G038082P04AtanValue q11EdgeS000G038082P04
    q11EdgeS000G038082P04LogArgument_exact q11EdgeS000G038082P04AtanArgument_exact q11EdgeS000G038082P04LogValue_exact q11EdgeS000G038082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P04U = N3.frac (517379561407756159459) (312772648958280205000) := rfl
  have hBridge5 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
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
  have hInt17 : 0 < (312772648958280205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312772648958280204999 rfl
  have hInt18 : (0 : Int) * 312772648958280205000 ≤ (517379561407756159459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517379561407756159459 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G038082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62554529791656041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62554529791656040 rfl
  have hInt22 : (0 : Int) * 62554529791656041 ≤ (4227585602500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4227585602500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G038082P04LogValue.lo = N3.frac (1108602611827) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G038082P04LogValue.hi = N3.frac (1108602613365) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1108602611827 : Int) * (2199023255552 : Int) = (1108602611827 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P04LogValue.lo) = N3.frac (1108602611827) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1108602613365 : Int) * (2199023255552 : Int) = (1108602613365 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P04LogValue.hi) = N3.frac (1108602613365) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G038082P04AtanValue.lo = N3.frac (105138276711) (68719476736) := rfl
  have hBridge37 : q11EdgeS000G038082P04AtanValue.hi = N3.frac (841106213689) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1108602611827 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1090420643725 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1090420643725) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27511773150394407913045517926400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (517379561407756159459 : Int) * (-1090420643725 : Int) * (27511773150394407913045517926400 : Int) = (-22566454176016145544204661109791 : Int) * 312772648958280205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P04LogValue.lo) - (1 : Rat))) = N3.frac (-22566454176016145544204661109791) (27511773150394407913045517926400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (134334829835910194887917568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4227585602500000 : Int) * (105138276711 : Int) * (134334829835910194887917568 : Int) = (13890033277971395418046875 : Int) * 62554529791656041 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS000G038082Y * q11EdgeS000G038082P04AtanValue.lo) = N3.frac (13890033277971395418046875) (134334829835910194887917568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27511773150394407913045517926400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (134334829835910194887917568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27511773150394407913045517926400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-22566454176016145544204661109791 : Int) * 134334829835910194887917568 + (13890033277971395418046875 : Int) * 27511773150394407913045517926400) * (27511773150394407913045517926400 : Int) = (-19721775360687603762588661109791 : Int) * 27511773150394407913045517926400 * 134334829835910194887917568 := rfl
  have hBridge57 : ((q11EdgeS000G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P04AtanValue.lo)) = N3.frac (-19721775360687603762588661109791) (27511773150394407913045517926400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1108602613365 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1090420642187 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1090420642187) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687794328759860197826137948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (517379561407756159459 : Int) * (-1090420642187 : Int) * (687794328759860197826137948160000 : Int) = (-564161353604673873159987554496833 : Int) * 312772648958280205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P04LogValue.hi) - (1 : Rat))) = N3.frac (-564161353604673873159987554496833) (687794328759860197826137948160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074678638687281559103340544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4227585602500000 : Int) * (841106213689 : Int) * (1074678638687281559103340544 : Int) = (111120266223903275394453125 : Int) * 62554529791656041 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G038082Y * q11EdgeS000G038082P04AtanValue.hi) = N3.frac (111120266223903275394453125) (1074678638687281559103340544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687794328759860197826137948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074678638687281559103340544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687794328759860197826137948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-564161353604673873159987554496833 : Int) * 1074678638687281559103340544 + (111120266223903275394453125 : Int) * 687794328759860197826137948160000) * (687794328759860197826137948160000 : Int) = (-493044383221375776907537554496833 : Int) * 687794328759860197826137948160000 * 1074678638687281559103340544 := rfl
  have hBridge77 : ((q11EdgeS000G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P04AtanValue.hi)) = N3.frac (-493044383221375776907537554496833) (687794328759860197826137948160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27511773150394407913045517926400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-788183342852 : Int) * 27511773150394407913045517926400 ≤ (-19721775360687603762588661109791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1527039522736230918914240937984 rfl
  have hInt80 : (-19721775360687603762588661109791 : Int) * 1099511627776 < ((-788183342852 : Int)+1) * 27511773150394407913045517926400 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25984733627658176994131276988415 rfl
  have hBridge81 : (rdn ((q11EdgeS000G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P04AtanValue.lo))) = N3.frac (-788183342852) 1099511627776 := root129_rdn_cert (-788183342852 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687794328759860197826137948160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-788183341579 : Int)-1) * 687794328759860197826137948160000 < (-493044383221375776907537554496833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170885070462011858130452025966591 rfl
  have hInt84 : (-493044383221375776907537554496833 : Int) * 1099511627776 ≤ (-788183341579 : Int) * 687794328759860197826137948160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 516909258297848339695685922193408 rfl
  have hBridge85 : (rup ((q11EdgeS000G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P04AtanValue.hi))) = N3.frac (-788183341579) 1099511627776 := root129_rup_cert (-788183341579 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G038082P04.g.lo = N3.frac (-197045835713) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-788183342852 : Int) * 274877906944 = (-197045835713 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P04AtanValue.lo))) = q11EdgeS000G038082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G038082P04.g.hi = N3.frac (-788183341579) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-788183341579 : Int) * 1099511627776 = (-788183341579 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P04AtanValue.hi))) = q11EdgeS000G038082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G038082P04.l.lo = N3.frac (1108602611827) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1108602611827 : Int) * 2199023255552 = (1108602611827 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P04LogValue.lo) = q11EdgeS000G038082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G038082P04.l.hi = N3.frac (1108602613365) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1108602613365 : Int) * 2199023255552 = (1108602613365 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P04LogValue.hi) = q11EdgeS000G038082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G038082P04.a.lo = N3.frac (105138276711) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (105138276711 : Int) * 68719476736 = (105138276711 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS000G038082P04AtanValue.lo = q11EdgeS000G038082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G038082P04.a.hi = N3.frac (841106213689) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (841106213689 : Int) * 549755813888 = (841106213689 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G038082P04AtanValue.hi = q11EdgeS000G038082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G038082P04_exact : edge (q11EdgeS000G038082X - pinnedEdge 4) q11EdgeS000G038082Y = q11EdgeS000G038082P04 := by
  rw [q11EdgeS000G038082P04U_exact]
  exact q11EdgeS000G038082P04AtU_exact

end Li2Lean.P0.Q11Data
end
