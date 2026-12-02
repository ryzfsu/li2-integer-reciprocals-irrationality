/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G015.Coordinates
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
def q11EdgeS003G015082P07U : Rat := ((789054960919718158907 : Rat) / 634269164899844605625)
def q11EdgeS003G015082P07LogArgument : Rat := ((652987998634064886244943611763281703434649 : Rat) / 402297373542746268289077209272411781640625)
def q11EdgeS003G015082P07AtanArgument : Rat := ((789054960919718158907 : Rat) / 174299361106250000000)
theorem q11EdgeS003G015082P07U_exact : q11EdgeS003G015082X - pinnedEdge 7 = q11EdgeS003G015082P07U := by
  have hBridge1 : q11EdgeS003G015082X = N3.frac (12020862171456346721881) (5074153319198756845000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (634269164899844605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12020862171456346721881 : Int) * 32 - (36 : Int) * 5074153319198756845000) * (634269164899844605625 : Int) = (789054960919718158907 : Int) * 5074153319198756845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G015082X - pinnedEdge 7) = N3.frac (789054960919718158907) (634269164899844605625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G015082P07U = N3.frac (789054960919718158907) (634269164899844605625) := rfl
  have hInt9 : (634269164899844605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (634269164899844605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (789054960919718158907 : Int) * 634269164899844605625 = (789054960919718158907 : Int) * 634269164899844605625 := rfl
  have hBridge12 : (q11EdgeS003G015082X - pinnedEdge 7) = q11EdgeS003G015082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G015082P07LogArgument_exact : q11EdgeS003G015082P07U ^ 2 + q11EdgeS003G015082Y ^ 2 = q11EdgeS003G015082P07LogArgument := by
  have hBridge1 : q11EdgeS003G015082P07U = N3.frac (789054960919718158907) (634269164899844605625) := rfl
  have hInt2 : (634269164899844605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (634269164899844605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (402297373542746268289077209272411781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (789054960919718158907 : Int) * (789054960919718158907 : Int) * (402297373542746268289077209272411781640625 : Int) = (622607731352017951021154549263281703434649 : Int) * 634269164899844605625 * 634269164899844605625 := rfl
  have hBridge6 : (q11EdgeS003G015082P07U * q11EdgeS003G015082P07U) = N3.frac (622607731352017951021154549263281703434649) (402297373542746268289077209272411781640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P07U ^ 2) = (q11EdgeS003G015082P07U * q11EdgeS003G015082P07U) := pow_two q11EdgeS003G015082P07U
  have hBridge8 : (q11EdgeS003G015082P07U ^ 2) = N3.frac (622607731352017951021154549263281703434649) (402297373542746268289077209272411781640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082Y = N3.frac (278878977770000000) (1014830663839751369) := rfl
  have hInt10 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1029881276269430446820037655737374161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (278878977770000000 : Int) * (278878977770000000 : Int) * (1029881276269430446820037655737374161 : Int) = (77773484242040154172900000000000000 : Int) * 1014830663839751369 * 1014830663839751369 := rfl
  have hBridge14 : (q11EdgeS003G015082Y * q11EdgeS003G015082Y) = N3.frac (77773484242040154172900000000000000) (1029881276269430446820037655737374161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G015082Y ^ 2) = (q11EdgeS003G015082Y * q11EdgeS003G015082Y) := pow_two q11EdgeS003G015082Y
  have hBridge16 : (q11EdgeS003G015082Y ^ 2) = N3.frac (77773484242040154172900000000000000) (1029881276269430446820037655737374161) := hBridge15.trans hBridge14
  have hInt17 : (402297373542746268289077209272411781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1029881276269430446820037655737374161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (402297373542746268289077209272411781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((622607731352017951021154549263281703434649 : Int) * 1029881276269430446820037655737374161 + (77773484242040154172900000000000000 : Int) * 402297373542746268289077209272411781640625) * (402297373542746268289077209272411781640625 : Int) = (652987998634064886244943611763281703434649 : Int) * 402297373542746268289077209272411781640625 * 1029881276269430446820037655737374161 := rfl
  have hBridge21 : ((q11EdgeS003G015082P07U ^ 2) + (q11EdgeS003G015082Y ^ 2)) = N3.frac (652987998634064886244943611763281703434649) (402297373542746268289077209272411781640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G015082P07LogArgument = N3.frac (652987998634064886244943611763281703434649) (402297373542746268289077209272411781640625) := rfl
  have hInt23 : (402297373542746268289077209272411781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (402297373542746268289077209272411781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (652987998634064886244943611763281703434649 : Int) * 402297373542746268289077209272411781640625 = (652987998634064886244943611763281703434649 : Int) * 402297373542746268289077209272411781640625 := rfl
  have hBridge26 : ((q11EdgeS003G015082P07U ^ 2) + (q11EdgeS003G015082Y ^ 2)) = q11EdgeS003G015082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G015082P07AtanArgument_exact : q11EdgeS003G015082P07U / q11EdgeS003G015082Y = q11EdgeS003G015082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G015082P07U = N3.frac (789054960919718158907) (634269164899844605625) := rfl
  have hBridge2 : q11EdgeS003G015082Y = N3.frac (278878977770000000) (1014830663839751369) := rfl
  have hInt3 : (634269164899844605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174299361106250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (278878977770000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (789054960919718158907 : Int) * 1014830663839751369 * (174299361106250000000 : Int) = (789054960919718158907 : Int) * 634269164899844605625 * (278878977770000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G015082P07U / q11EdgeS003G015082Y) = N3.frac (789054960919718158907) (174299361106250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G015082P07AtanArgument = N3.frac (789054960919718158907) (174299361106250000000) := rfl
  have hInt10 : (174299361106250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (174299361106250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (789054960919718158907 : Int) * 174299361106250000000 = (789054960919718158907 : Int) * 174299361106250000000 := rfl
  have hBridge13 : (q11EdgeS003G015082P07U / q11EdgeS003G015082Y) = q11EdgeS003G015082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G015082P07LogK : Int := 1
def q11EdgeS003G015082P07LogDown : Rat := ((892334805685 : Rat) / 1099511627776)
def q11EdgeS003G015082P07LogUp : Rat := ((446167402843 : Rat) / 549755813888)
def q11EdgeS003G015082P07LogY : Rat := ((-207176822091 : Rat) / 1991846433461)
theorem q11EdgeS003G015082P07LogK_exact : logRed q11EdgeS003G015082P07LogArgument = q11EdgeS003G015082P07LogK := by
  have hBridge1 : q11EdgeS003G015082P07LogArgument = N3.frac (652987998634064886244943611763281703434649) (402297373542746268289077209272411781640625) := rfl
  have hInt2 : (402297373542746268289077209272411781640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-158005311276008645751178797910906425713401 : Int) * 652987998634064886244943611763281703434649 + (256465934825971139687276196205597032490866 : Int) * 402297373542746268289077209272411781640625 = 1 := rfl
  have hBridge4 : q11EdgeS003G015082P07LogArgument.num = (652987998634064886244943611763281703434649 : Int) ∧ q11EdgeS003G015082P07LogArgument.den = (402297373542746268289077209272411781640625 : Nat) := N3.canonical hInt2 (-158005311276008645751178797910906425713401) (256465934825971139687276196205597032490866) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 652987998634064886244943611763281703434649 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (652987998634064886244943611763281703434649 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 652987998634064886244943611763281703434649 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 402297373542746268289077209272411781640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (402297373542746268289077209272411781640625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 402297373542746268289077209272411781640625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (402297373542746268289077209272411781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (402297373542746268289077209272411781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (652987998634064886244943611763281703434649 : Int) * 1 * (402297373542746268289077209272411781640625 : Int) = (652987998634064886244943611763281703434649 : Int) * 402297373542746268289077209272411781640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G015082P07LogArgument / pow2z (0 : Int)) = N3.frac (652987998634064886244943611763281703434649) (402297373542746268289077209272411781640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (402297373542746268289077209272411781640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402297373542746268289077209272411781640624 rfl
  have hInt41 : (4 : Int) * 402297373542746268289077209272411781640625 < (652987998634064886244943611763281703434649 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 349774501731209585578521998200197983741446 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G015082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G015082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G015082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 652987998634064886244943611763281703434649 : Int) - (Nat.log2 402297373542746268289077209272411781640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G015082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G015082P07LogDown_exact : rdn (q11EdgeS003G015082P07LogArgument / pow2z q11EdgeS003G015082P07LogK) = q11EdgeS003G015082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G015082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G015082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G015082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P07LogArgument = N3.frac (652987998634064886244943611763281703434649) (402297373542746268289077209272411781640625) := rfl
  have hInt10 : (402297373542746268289077209272411781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (804594747085492536578154418544823563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (652987998634064886244943611763281703434649 : Int) * 1 * (804594747085492536578154418544823563281250 : Int) = (652987998634064886244943611763281703434649 : Int) * 402297373542746268289077209272411781640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P07LogArgument / pow2z q11EdgeS003G015082P07LogK) = N3.frac (652987998634064886244943611763281703434649) (804594747085492536578154418544823563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (804594747085492536578154418544823563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (892334805685 : Int) * 804594747085492536578154418544823563281250 ≤ (652987998634064886244943611763281703434649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 628444928797044931059152527885492275304374 rfl
  have hInt18 : (652987998634064886244943611763281703434649 : Int) * 1099511627776 < ((892334805685 : Int)+1) * 804594747085492536578154418544823563281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176149818288447605519001890659331287976875 rfl
  have hBridge19 : (rdn (q11EdgeS003G015082P07LogArgument / pow2z q11EdgeS003G015082P07LogK)) = N3.frac (892334805685) 1099511627776 := root129_rdn_cert (892334805685 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G015082P07LogDown = N3.frac (892334805685) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (892334805685 : Int) * 1099511627776 = (892334805685 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G015082P07LogArgument / pow2z q11EdgeS003G015082P07LogK)) = q11EdgeS003G015082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G015082P07LogUp_exact : rup (q11EdgeS003G015082P07LogArgument / pow2z q11EdgeS003G015082P07LogK) = q11EdgeS003G015082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G015082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G015082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G015082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P07LogArgument = N3.frac (652987998634064886244943611763281703434649) (402297373542746268289077209272411781640625) := rfl
  have hInt10 : (402297373542746268289077209272411781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (804594747085492536578154418544823563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (652987998634064886244943611763281703434649 : Int) * 1 * (804594747085492536578154418544823563281250 : Int) = (652987998634064886244943611763281703434649 : Int) * 402297373542746268289077209272411781640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P07LogArgument / pow2z q11EdgeS003G015082P07LogK) = N3.frac (652987998634064886244943611763281703434649) (804594747085492536578154418544823563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (804594747085492536578154418544823563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((892334805686 : Int)-1) * 804594747085492536578154418544823563281250 < (652987998634064886244943611763281703434649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 628444928797044931059152527885492275304373 rfl
  have hInt18 : (652987998634064886244943611763281703434649 : Int) * 1099511627776 ≤ (892334805686 : Int) * 804594747085492536578154418544823563281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176149818288447605519001890659331287976876 rfl
  have hBridge19 : (rup (q11EdgeS003G015082P07LogArgument / pow2z q11EdgeS003G015082P07LogK)) = N3.frac (892334805686) 1099511627776 := root129_rup_cert (892334805686 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G015082P07LogUp = N3.frac (446167402843) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (892334805686 : Int) * 549755813888 = (446167402843 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G015082P07LogArgument / pow2z q11EdgeS003G015082P07LogK)) = q11EdgeS003G015082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G015082P07LogY_exact : logCoordinate q11EdgeS003G015082P07LogDown = q11EdgeS003G015082P07LogY := by
  have hBridge1 : q11EdgeS003G015082P07LogDown = N3.frac (892334805685) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((892334805685 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-207176822091 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G015082P07LogDown - (1 : Rat)) = N3.frac (-207176822091) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((892334805685 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1991846433461 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G015082P07LogDown + (1 : Rat)) = N3.frac (1991846433461) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-207176822091 : Int) * 1099511627776 * (1991846433461 : Int) = (-207176822091 : Int) * 1099511627776 * (1991846433461 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G015082P07LogDown - (1 : Rat)) / (q11EdgeS003G015082P07LogDown + (1 : Rat))) = N3.frac (-207176822091) (1991846433461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G015082P07LogDown = ((q11EdgeS003G015082P07LogDown - (1 : Rat)) / (q11EdgeS003G015082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G015082P07LogDown = N3.frac (-207176822091) (1991846433461) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G015082P07LogY = N3.frac (-207176822091) (1991846433461) := rfl
  have hInt23 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-207176822091 : Int) * 1991846433461 = (-207176822091 : Int) * 1991846433461 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G015082P07LogDown = q11EdgeS003G015082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G015082P07LogH0 : Rat := ((379833088815295940114604058776624967427666679510448742387374303446734294489811760876076793897757386177617208214024108450481452 : Rat) / 378459361870138606163074285891063682127497848555457263093309477112104860326401855586361388268641638091141637206756473077991385)
def q11EdgeS003G015082P07LogH1 : Rat := ((96015055523951837605582709470009868776339987706237918511477754918680293563834627227381286323199288321 : Rat) / 286173096543770315871158210444259852419145202447418615239840983898667401052254983097880244797499195555)
def q11EdgeS003G015082P07LogH2 : Rat := ((4846154398386692163928449254465434890709332792851636182418364769363317261152 : Rat) / 24043397884626445738898749554904707257779814135245047977199281122374454482985)
def q11EdgeS003G015082P07LogH3 : Rat := ((174617286016506195225513434825567264239854773156231 : Rat) / 1212032134718941471407281726260705431019187751392957)
def q11EdgeS003G015082P07LogH4 : Rat := ((44028274479909897695334260 : Rat) / 392777769234639284143413579)
def q11EdgeS003G015082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G015082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G015082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G015082P07LogP1 : Rat := ((42922235611725865612281 : Rat) / 3967452214491305900438521)
def q11EdgeS003G015082P07LogP2 : Rat := ((1842318309908508092986022595164474071018022961 : Rat) / 15740677074271967161133528912476693909340100667441)
def q11EdgeS003G015082P07LogP3 : Rat := ((79076420569689575728684594695425768345749889720908710084572381584041 : Rat) / 62450384115912846075061687155596642227999517234402722018699431486686894761)
def q11EdgeS003G015082P07LogP4 : Rat := ((3394136755024141668991034771339510372960310027128383299478463127586849250534613289123207521 : Rat) / 247768914756511095992344770947411127635623551902526939601593925453391689222731587097731813677488481)
def q11EdgeS003G015082P07LogP5 : Rat := ((145683937497564883863327012197626636987379025063405855830085295446328287022664149859760929866102206635877289165401 : Rat) / 983011329532827548475517625691074499032461944299888995047557083408064572276368456068471138360108150886082174563003826176601)
def q11EdgeS003G015082P07LogP6 : Rat := ((6253080290114424644432750809259179926212406361362859155353084969763153816920428200436707259507069303073672868807995521016637284345889681 : Rat) / 3900050476225059509276778258330699685666330942233207798505886462746975650395265062622161690821447458492072276489159399337176135239295514104689247121)
theorem q11EdgeS003G015082P07LogH6_exact : hsum (q11EdgeS003G015082P07LogY ^ 2) 6 0 = q11EdgeS003G015082P07LogH6 := by
  have hBridge1 : q11EdgeS003G015082P07LogY = N3.frac (-207176822091) (1991846433461) := rfl
  have hInt2 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-207176822091 : Int) * (-207176822091 : Int) * (3967452214491305900438521 : Int) = (42922235611725865612281 : Int) * 1991846433461 * 1991846433461 := rfl
  have hBridge6 : (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogY) = N3.frac (42922235611725865612281) (3967452214491305900438521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P07LogY ^ 2) = (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogY) := pow_two q11EdgeS003G015082P07LogY
  have hBridge8 : (q11EdgeS003G015082P07LogY ^ 2) = N3.frac (42922235611725865612281) (3967452214491305900438521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G015082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G015082P07LogH5_exact : hsum (q11EdgeS003G015082P07LogY ^ 2) 5 1 = q11EdgeS003G015082P07LogH5 := by
  have hBridge1 : q11EdgeS003G015082P07LogY = N3.frac (-207176822091) (1991846433461) := rfl
  have hInt2 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-207176822091 : Int) * (-207176822091 : Int) * (3967452214491305900438521 : Int) = (42922235611725865612281 : Int) * 1991846433461 * 1991846433461 := rfl
  have hBridge6 : (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogY) = N3.frac (42922235611725865612281) (3967452214491305900438521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P07LogY ^ 2) = (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogY) := pow_two q11EdgeS003G015082P07LogY
  have hBridge8 : (q11EdgeS003G015082P07LogY ^ 2) = N3.frac (42922235611725865612281) (3967452214491305900438521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42922235611725865612281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3967452214491305900438521 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G015082P07LogY ^ 2) * q11EdgeS003G015082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G015082P07LogY ^ 2) * q11EdgeS003G015082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G015082P07LogY ^ 2) * q11EdgeS003G015082P07LogH6)) = q11EdgeS003G015082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P07LogY ^ 2) 5 0 q11EdgeS003G015082P07LogH6 q11EdgeS003G015082P07LogH5 q11EdgeS003G015082P07LogH6_exact hBridge32
theorem q11EdgeS003G015082P07LogH4_exact : hsum (q11EdgeS003G015082P07LogY ^ 2) 4 2 = q11EdgeS003G015082P07LogH4 := by
  have hBridge1 : q11EdgeS003G015082P07LogY = N3.frac (-207176822091) (1991846433461) := rfl
  have hInt2 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-207176822091 : Int) * (-207176822091 : Int) * (3967452214491305900438521 : Int) = (42922235611725865612281 : Int) * 1991846433461 * 1991846433461 := rfl
  have hBridge6 : (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogY) = N3.frac (42922235611725865612281) (3967452214491305900438521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P07LogY ^ 2) = (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogY) := pow_two q11EdgeS003G015082P07LogY
  have hBridge8 : (q11EdgeS003G015082P07LogY ^ 2) = N3.frac (42922235611725865612281) (3967452214491305900438521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P07LogH4 = N3.frac (44028274479909897695334260) (392777769234639284143413579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43641974359404364904823731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42922235611725865612281 : Int) * (1 : Int) * (43641974359404364904823731 : Int) = (42922235611725865612281 : Int) * 3967452214491305900438521 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G015082P07LogY ^ 2) * q11EdgeS003G015082P07LogH5) = N3.frac (42922235611725865612281) (43641974359404364904823731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43641974359404364904823731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (392777769234639284143413579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43641974359404364904823731 + (42922235611725865612281 : Int) * 9) * (392777769234639284143413579 : Int) = (44028274479909897695334260 : Int) * 9 * 43641974359404364904823731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G015082P07LogY ^ 2) * q11EdgeS003G015082P07LogH5)) = N3.frac (44028274479909897695334260) (392777769234639284143413579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (392777769234639284143413579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (392777769234639284143413579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44028274479909897695334260 : Int) * 392777769234639284143413579 = (44028274479909897695334260 : Int) * 392777769234639284143413579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G015082P07LogY ^ 2) * q11EdgeS003G015082P07LogH5)) = q11EdgeS003G015082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P07LogY ^ 2) 4 1 q11EdgeS003G015082P07LogH5 q11EdgeS003G015082P07LogH4 q11EdgeS003G015082P07LogH5_exact hBridge32
theorem q11EdgeS003G015082P07LogH3_exact : hsum (q11EdgeS003G015082P07LogY ^ 2) 3 3 = q11EdgeS003G015082P07LogH3 := by
  have hBridge1 : q11EdgeS003G015082P07LogY = N3.frac (-207176822091) (1991846433461) := rfl
  have hInt2 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-207176822091 : Int) * (-207176822091 : Int) * (3967452214491305900438521 : Int) = (42922235611725865612281 : Int) * 1991846433461 * 1991846433461 := rfl
  have hBridge6 : (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogY) = N3.frac (42922235611725865612281) (3967452214491305900438521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P07LogY ^ 2) = (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogY) := pow_two q11EdgeS003G015082P07LogY
  have hBridge8 : (q11EdgeS003G015082P07LogY ^ 2) = N3.frac (42922235611725865612281) (3967452214491305900438521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P07LogH3 = N3.frac (174617286016506195225513434825567264239854773156231) (1212032134718941471407281726260705431019187751392957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P07LogH4 = N3.frac (44028274479909897695334260) (392777769234639284143413579) := rfl
  have hInt19 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (392777769234639284143413579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (173147447816991638772468818037243633002741107341851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42922235611725865612281 : Int) * (44028274479909897695334260 : Int) * (173147447816991638772468818037243633002741107341851 : Int) = (209976885644936636149230969760518748159095116340 : Int) * 3967452214491305900438521 * 392777769234639284143413579 := rfl
  have hBridge23 : ((q11EdgeS003G015082P07LogY ^ 2) * q11EdgeS003G015082P07LogH4) = N3.frac (209976885644936636149230969760518748159095116340) (173147447816991638772468818037243633002741107341851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (173147447816991638772468818037243633002741107341851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1212032134718941471407281726260705431019187751392957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 173147447816991638772468818037243633002741107341851 + (209976885644936636149230969760518748159095116340 : Int) * 7) * (1212032134718941471407281726260705431019187751392957 : Int) = (174617286016506195225513434825567264239854773156231 : Int) * 7 * 173147447816991638772468818037243633002741107341851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G015082P07LogY ^ 2) * q11EdgeS003G015082P07LogH4)) = N3.frac (174617286016506195225513434825567264239854773156231) (1212032134718941471407281726260705431019187751392957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1212032134718941471407281726260705431019187751392957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1212032134718941471407281726260705431019187751392957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (174617286016506195225513434825567264239854773156231 : Int) * 1212032134718941471407281726260705431019187751392957 = (174617286016506195225513434825567264239854773156231 : Int) * 1212032134718941471407281726260705431019187751392957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G015082P07LogY ^ 2) * q11EdgeS003G015082P07LogH4)) = q11EdgeS003G015082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P07LogY ^ 2) 3 2 q11EdgeS003G015082P07LogH4 q11EdgeS003G015082P07LogH3 q11EdgeS003G015082P07LogH4_exact hBridge32
theorem q11EdgeS003G015082P07LogH2_exact : hsum (q11EdgeS003G015082P07LogY ^ 2) 2 4 = q11EdgeS003G015082P07LogH2 := by
  have hBridge1 : q11EdgeS003G015082P07LogY = N3.frac (-207176822091) (1991846433461) := rfl
  have hInt2 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-207176822091 : Int) * (-207176822091 : Int) * (3967452214491305900438521 : Int) = (42922235611725865612281 : Int) * 1991846433461 * 1991846433461 := rfl
  have hBridge6 : (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogY) = N3.frac (42922235611725865612281) (3967452214491305900438521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P07LogY ^ 2) = (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogY) := pow_two q11EdgeS003G015082P07LogY
  have hBridge8 : (q11EdgeS003G015082P07LogY ^ 2) = N3.frac (42922235611725865612281) (3967452214491305900438521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P07LogH2 = N3.frac (4846154398386692163928449254465434890709332792851636182418364769363317261152) (24043397884626445738898749554904707257779814135245047977199281122374454482985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P07LogH3 = N3.frac (174617286016506195225513434825567264239854773156231) (1212032134718941471407281726260705431019187751392957) := rfl
  have hInt19 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1212032134718941471407281726260705431019187751392957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4808679576925289147779749910980941451555962827049009595439856224474890896597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42922235611725865612281 : Int) * (174617286016506195225513434825567264239854773156231 : Int) * (4808679576925289147779749910980941451555962827049009595439856224474890896597 : Int) = (7494964292280603229739868696898687830673993160525317395701708977685272911 : Int) * 3967452214491305900438521 * 1212032134718941471407281726260705431019187751392957 := rfl
  have hBridge23 : ((q11EdgeS003G015082P07LogY ^ 2) * q11EdgeS003G015082P07LogH3) = N3.frac (7494964292280603229739868696898687830673993160525317395701708977685272911) (4808679576925289147779749910980941451555962827049009595439856224474890896597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4808679576925289147779749910980941451555962827049009595439856224474890896597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24043397884626445738898749554904707257779814135245047977199281122374454482985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4808679576925289147779749910980941451555962827049009595439856224474890896597 + (7494964292280603229739868696898687830673993160525317395701708977685272911 : Int) * 5) * (24043397884626445738898749554904707257779814135245047977199281122374454482985 : Int) = (4846154398386692163928449254465434890709332792851636182418364769363317261152 : Int) * 5 * 4808679576925289147779749910980941451555962827049009595439856224474890896597 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G015082P07LogY ^ 2) * q11EdgeS003G015082P07LogH3)) = N3.frac (4846154398386692163928449254465434890709332792851636182418364769363317261152) (24043397884626445738898749554904707257779814135245047977199281122374454482985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24043397884626445738898749554904707257779814135245047977199281122374454482985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24043397884626445738898749554904707257779814135245047977199281122374454482985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4846154398386692163928449254465434890709332792851636182418364769363317261152 : Int) * 24043397884626445738898749554904707257779814135245047977199281122374454482985 = (4846154398386692163928449254465434890709332792851636182418364769363317261152 : Int) * 24043397884626445738898749554904707257779814135245047977199281122374454482985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G015082P07LogY ^ 2) * q11EdgeS003G015082P07LogH3)) = q11EdgeS003G015082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P07LogY ^ 2) 2 3 q11EdgeS003G015082P07LogH3 q11EdgeS003G015082P07LogH2 q11EdgeS003G015082P07LogH3_exact hBridge32
theorem q11EdgeS003G015082P07LogH1_exact : hsum (q11EdgeS003G015082P07LogY ^ 2) 1 5 = q11EdgeS003G015082P07LogH1 := by
  have hBridge1 : q11EdgeS003G015082P07LogY = N3.frac (-207176822091) (1991846433461) := rfl
  have hInt2 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-207176822091 : Int) * (-207176822091 : Int) * (3967452214491305900438521 : Int) = (42922235611725865612281 : Int) * 1991846433461 * 1991846433461 := rfl
  have hBridge6 : (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogY) = N3.frac (42922235611725865612281) (3967452214491305900438521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P07LogY ^ 2) = (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogY) := pow_two q11EdgeS003G015082P07LogY
  have hBridge8 : (q11EdgeS003G015082P07LogY ^ 2) = N3.frac (42922235611725865612281) (3967452214491305900438521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P07LogH1 = N3.frac (96015055523951837605582709470009868776339987706237918511477754918680293563834627227381286323199288321) (286173096543770315871158210444259852419145202447418615239840983898667401052254983097880244797499195555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P07LogH2 = N3.frac (4846154398386692163928449254465434890709332792851636182418364769363317261152) (24043397884626445738898749554904707257779814135245047977199281122374454482985) := rfl
  have hInt19 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24043397884626445738898749554904707257779814135245047977199281122374454482985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (95391032181256771957052736814753284139715067482472871746613661299555800350751661032626748265833065185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42922235611725865612281 : Int) * (4846154398386692163928449254465434890709332792851636182418364769363317261152 : Int) * (95391032181256771957052736814753284139715067482472871746613661299555800350751661032626748265833065185 : Int) = (208007780898355216176657551752194878874973407921682254954697873041497737694322064918179352455407712 : Int) * 3967452214491305900438521 * 24043397884626445738898749554904707257779814135245047977199281122374454482985 := rfl
  have hBridge23 : ((q11EdgeS003G015082P07LogY ^ 2) * q11EdgeS003G015082P07LogH2) = N3.frac (208007780898355216176657551752194878874973407921682254954697873041497737694322064918179352455407712) (95391032181256771957052736814753284139715067482472871746613661299555800350751661032626748265833065185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (95391032181256771957052736814753284139715067482472871746613661299555800350751661032626748265833065185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (286173096543770315871158210444259852419145202447418615239840983898667401052254983097880244797499195555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 95391032181256771957052736814753284139715067482472871746613661299555800350751661032626748265833065185 + (208007780898355216176657551752194878874973407921682254954697873041497737694322064918179352455407712 : Int) * 3) * (286173096543770315871158210444259852419145202447418615239840983898667401052254983097880244797499195555 : Int) = (96015055523951837605582709470009868776339987706237918511477754918680293563834627227381286323199288321 : Int) * 3 * 95391032181256771957052736814753284139715067482472871746613661299555800350751661032626748265833065185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G015082P07LogY ^ 2) * q11EdgeS003G015082P07LogH2)) = N3.frac (96015055523951837605582709470009868776339987706237918511477754918680293563834627227381286323199288321) (286173096543770315871158210444259852419145202447418615239840983898667401052254983097880244797499195555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (286173096543770315871158210444259852419145202447418615239840983898667401052254983097880244797499195555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (286173096543770315871158210444259852419145202447418615239840983898667401052254983097880244797499195555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (96015055523951837605582709470009868776339987706237918511477754918680293563834627227381286323199288321 : Int) * 286173096543770315871158210444259852419145202447418615239840983898667401052254983097880244797499195555 = (96015055523951837605582709470009868776339987706237918511477754918680293563834627227381286323199288321 : Int) * 286173096543770315871158210444259852419145202447418615239840983898667401052254983097880244797499195555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G015082P07LogY ^ 2) * q11EdgeS003G015082P07LogH2)) = q11EdgeS003G015082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P07LogY ^ 2) 1 4 q11EdgeS003G015082P07LogH2 q11EdgeS003G015082P07LogH1 q11EdgeS003G015082P07LogH2_exact hBridge32
theorem q11EdgeS003G015082P07LogH0_exact : hsum (q11EdgeS003G015082P07LogY ^ 2) 0 6 = q11EdgeS003G015082P07LogH0 := by
  have hBridge1 : q11EdgeS003G015082P07LogY = N3.frac (-207176822091) (1991846433461) := rfl
  have hInt2 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-207176822091 : Int) * (-207176822091 : Int) * (3967452214491305900438521 : Int) = (42922235611725865612281 : Int) * 1991846433461 * 1991846433461 := rfl
  have hBridge6 : (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogY) = N3.frac (42922235611725865612281) (3967452214491305900438521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P07LogY ^ 2) = (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogY) := pow_two q11EdgeS003G015082P07LogY
  have hBridge8 : (q11EdgeS003G015082P07LogY ^ 2) = N3.frac (42922235611725865612281) (3967452214491305900438521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P07LogH0 = N3.frac (379833088815295940114604058776624967427666679510448742387374303446734294489811760876076793897757386177617208214024108450481452) (378459361870138606163074285891063682127497848555457263093309477112104860326401855586361388268641638091141637206756473077991385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P07LogH1 = N3.frac (96015055523951837605582709470009868776339987706237918511477754918680293563834627227381286323199288321) (286173096543770315871158210444259852419145202447418615239840983898667401052254983097880244797499195555) := rfl
  have hInt19 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (286173096543770315871158210444259852419145202447418615239840983898667401052254983097880244797499195555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (378459361870138606163074285891063682127497848555457263093309477112104860326401855586361388268641638091141637206756473077991385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42922235611725865612281 : Int) * (96015055523951837605582709470009868776339987706237918511477754918680293563834627227381286323199288321 : Int) * (378459361870138606163074285891063682127497848555457263093309477112104860326401855586361388268641638091141637206756473077991385 : Int) = (1373726945157333951529772885561285300168830954991479294064826334629434163409905289715405629115748086475571007267635372490067 : Int) * 3967452214491305900438521 * 286173096543770315871158210444259852419145202447418615239840983898667401052254983097880244797499195555 := rfl
  have hBridge23 : ((q11EdgeS003G015082P07LogY ^ 2) * q11EdgeS003G015082P07LogH1) = N3.frac (1373726945157333951529772885561285300168830954991479294064826334629434163409905289715405629115748086475571007267635372490067) (378459361870138606163074285891063682127497848555457263093309477112104860326401855586361388268641638091141637206756473077991385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (378459361870138606163074285891063682127497848555457263093309477112104860326401855586361388268641638091141637206756473077991385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (378459361870138606163074285891063682127497848555457263093309477112104860326401855586361388268641638091141637206756473077991385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 378459361870138606163074285891063682127497848555457263093309477112104860326401855586361388268641638091141637206756473077991385 + (1373726945157333951529772885561285300168830954991479294064826334629434163409905289715405629115748086475571007267635372490067 : Int) * 1) * (378459361870138606163074285891063682127497848555457263093309477112104860326401855586361388268641638091141637206756473077991385 : Int) = (379833088815295940114604058776624967427666679510448742387374303446734294489811760876076793897757386177617208214024108450481452 : Int) * 1 * 378459361870138606163074285891063682127497848555457263093309477112104860326401855586361388268641638091141637206756473077991385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G015082P07LogY ^ 2) * q11EdgeS003G015082P07LogH1)) = N3.frac (379833088815295940114604058776624967427666679510448742387374303446734294489811760876076793897757386177617208214024108450481452) (378459361870138606163074285891063682127497848555457263093309477112104860326401855586361388268641638091141637206756473077991385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (378459361870138606163074285891063682127497848555457263093309477112104860326401855586361388268641638091141637206756473077991385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (378459361870138606163074285891063682127497848555457263093309477112104860326401855586361388268641638091141637206756473077991385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (379833088815295940114604058776624967427666679510448742387374303446734294489811760876076793897757386177617208214024108450481452 : Int) * 378459361870138606163074285891063682127497848555457263093309477112104860326401855586361388268641638091141637206756473077991385 = (379833088815295940114604058776624967427666679510448742387374303446734294489811760876076793897757386177617208214024108450481452 : Int) * 378459361870138606163074285891063682127497848555457263093309477112104860326401855586361388268641638091141637206756473077991385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G015082P07LogY ^ 2) * q11EdgeS003G015082P07LogH1)) = q11EdgeS003G015082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P07LogY ^ 2) 0 5 q11EdgeS003G015082P07LogH1 q11EdgeS003G015082P07LogH0 q11EdgeS003G015082P07LogH1_exact hBridge32
theorem q11EdgeS003G015082P07LogP0_exact : (q11EdgeS003G015082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G015082P07LogP0 := by
  have hBridge1 : q11EdgeS003G015082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G015082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G015082P07LogP1_exact : (q11EdgeS003G015082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G015082P07LogP1 := by
  have hBridge1 : q11EdgeS003G015082P07LogP1 = N3.frac (42922235611725865612281) (3967452214491305900438521) := rfl
  have hBridge2 : q11EdgeS003G015082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G015082P07LogY = N3.frac (-207176822091) (1991846433461) := rfl
  have hInt4 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-207176822091 : Int) * (-207176822091 : Int) * (3967452214491305900438521 : Int) = (42922235611725865612281 : Int) * 1991846433461 * 1991846433461 := rfl
  have hBridge8 : (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogY) = N3.frac (42922235611725865612281) (3967452214491305900438521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P07LogY ^ 2) = (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogY) := pow_two q11EdgeS003G015082P07LogY
  have hBridge10 : (q11EdgeS003G015082P07LogY ^ 2) = N3.frac (42922235611725865612281) (3967452214491305900438521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (42922235611725865612281 : Int) * (3967452214491305900438521 : Int) = (42922235611725865612281 : Int) * 1 * 3967452214491305900438521 := rfl
  have hBridge15 : (q11EdgeS003G015082P07LogP0 * (q11EdgeS003G015082P07LogY ^ 2)) = N3.frac (42922235611725865612281) (3967452214491305900438521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42922235611725865612281 : Int) * 3967452214491305900438521 = (42922235611725865612281 : Int) * 3967452214491305900438521 := rfl
  have hBridge19 : (q11EdgeS003G015082P07LogP0 * (q11EdgeS003G015082P07LogY ^ 2)) = q11EdgeS003G015082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P07LogY ^ 2) 0 q11EdgeS003G015082P07LogP0 q11EdgeS003G015082P07LogP1 q11EdgeS003G015082P07LogP0_exact hBridge19
theorem q11EdgeS003G015082P07LogP2_exact : (q11EdgeS003G015082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G015082P07LogP2 := by
  have hBridge1 : q11EdgeS003G015082P07LogP2 = N3.frac (1842318309908508092986022595164474071018022961) (15740677074271967161133528912476693909340100667441) := rfl
  have hBridge2 : q11EdgeS003G015082P07LogP1 = N3.frac (42922235611725865612281) (3967452214491305900438521) := rfl
  have hBridge3 : q11EdgeS003G015082P07LogY = N3.frac (-207176822091) (1991846433461) := rfl
  have hInt4 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-207176822091 : Int) * (-207176822091 : Int) * (3967452214491305900438521 : Int) = (42922235611725865612281 : Int) * 1991846433461 * 1991846433461 := rfl
  have hBridge8 : (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogY) = N3.frac (42922235611725865612281) (3967452214491305900438521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P07LogY ^ 2) = (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogY) := pow_two q11EdgeS003G015082P07LogY
  have hBridge10 : (q11EdgeS003G015082P07LogY ^ 2) = N3.frac (42922235611725865612281) (3967452214491305900438521) := hBridge9.trans hBridge8
  have hInt11 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15740677074271967161133528912476693909340100667441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42922235611725865612281 : Int) * (42922235611725865612281 : Int) * (15740677074271967161133528912476693909340100667441 : Int) = (1842318309908508092986022595164474071018022961 : Int) * 3967452214491305900438521 * 3967452214491305900438521 := rfl
  have hBridge15 : (q11EdgeS003G015082P07LogP1 * (q11EdgeS003G015082P07LogY ^ 2)) = N3.frac (1842318309908508092986022595164474071018022961) (15740677074271967161133528912476693909340100667441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15740677074271967161133528912476693909340100667441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15740677074271967161133528912476693909340100667441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1842318309908508092986022595164474071018022961 : Int) * 15740677074271967161133528912476693909340100667441 = (1842318309908508092986022595164474071018022961 : Int) * 15740677074271967161133528912476693909340100667441 := rfl
  have hBridge19 : (q11EdgeS003G015082P07LogP1 * (q11EdgeS003G015082P07LogY ^ 2)) = q11EdgeS003G015082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P07LogY ^ 2) 1 q11EdgeS003G015082P07LogP1 q11EdgeS003G015082P07LogP2 q11EdgeS003G015082P07LogP1_exact hBridge19
theorem q11EdgeS003G015082P07LogP3_exact : (q11EdgeS003G015082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G015082P07LogP3 := by
  have hBridge1 : q11EdgeS003G015082P07LogP3 = N3.frac (79076420569689575728684594695425768345749889720908710084572381584041) (62450384115912846075061687155596642227999517234402722018699431486686894761) := rfl
  have hBridge2 : q11EdgeS003G015082P07LogP2 = N3.frac (1842318309908508092986022595164474071018022961) (15740677074271967161133528912476693909340100667441) := rfl
  have hBridge3 : q11EdgeS003G015082P07LogY = N3.frac (-207176822091) (1991846433461) := rfl
  have hInt4 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-207176822091 : Int) * (-207176822091 : Int) * (3967452214491305900438521 : Int) = (42922235611725865612281 : Int) * 1991846433461 * 1991846433461 := rfl
  have hBridge8 : (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogY) = N3.frac (42922235611725865612281) (3967452214491305900438521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P07LogY ^ 2) = (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogY) := pow_two q11EdgeS003G015082P07LogY
  have hBridge10 : (q11EdgeS003G015082P07LogY ^ 2) = N3.frac (42922235611725865612281) (3967452214491305900438521) := hBridge9.trans hBridge8
  have hInt11 : (15740677074271967161133528912476693909340100667441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62450384115912846075061687155596642227999517234402722018699431486686894761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1842318309908508092986022595164474071018022961 : Int) * (42922235611725865612281 : Int) * (62450384115912846075061687155596642227999517234402722018699431486686894761 : Int) = (79076420569689575728684594695425768345749889720908710084572381584041 : Int) * 15740677074271967161133528912476693909340100667441 * 3967452214491305900438521 := rfl
  have hBridge15 : (q11EdgeS003G015082P07LogP2 * (q11EdgeS003G015082P07LogY ^ 2)) = N3.frac (79076420569689575728684594695425768345749889720908710084572381584041) (62450384115912846075061687155596642227999517234402722018699431486686894761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62450384115912846075061687155596642227999517234402722018699431486686894761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62450384115912846075061687155596642227999517234402722018699431486686894761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79076420569689575728684594695425768345749889720908710084572381584041 : Int) * 62450384115912846075061687155596642227999517234402722018699431486686894761 = (79076420569689575728684594695425768345749889720908710084572381584041 : Int) * 62450384115912846075061687155596642227999517234402722018699431486686894761 := rfl
  have hBridge19 : (q11EdgeS003G015082P07LogP2 * (q11EdgeS003G015082P07LogY ^ 2)) = q11EdgeS003G015082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P07LogY ^ 2) 2 q11EdgeS003G015082P07LogP2 q11EdgeS003G015082P07LogP3 q11EdgeS003G015082P07LogP2_exact hBridge19
theorem q11EdgeS003G015082P07LogP4_exact : (q11EdgeS003G015082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G015082P07LogP4 := by
  have hBridge1 : q11EdgeS003G015082P07LogP4 = N3.frac (3394136755024141668991034771339510372960310027128383299478463127586849250534613289123207521) (247768914756511095992344770947411127635623551902526939601593925453391689222731587097731813677488481) := rfl
  have hBridge2 : q11EdgeS003G015082P07LogP3 = N3.frac (79076420569689575728684594695425768345749889720908710084572381584041) (62450384115912846075061687155596642227999517234402722018699431486686894761) := rfl
  have hBridge3 : q11EdgeS003G015082P07LogY = N3.frac (-207176822091) (1991846433461) := rfl
  have hInt4 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-207176822091 : Int) * (-207176822091 : Int) * (3967452214491305900438521 : Int) = (42922235611725865612281 : Int) * 1991846433461 * 1991846433461 := rfl
  have hBridge8 : (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogY) = N3.frac (42922235611725865612281) (3967452214491305900438521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P07LogY ^ 2) = (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogY) := pow_two q11EdgeS003G015082P07LogY
  have hBridge10 : (q11EdgeS003G015082P07LogY ^ 2) = N3.frac (42922235611725865612281) (3967452214491305900438521) := hBridge9.trans hBridge8
  have hInt11 : (62450384115912846075061687155596642227999517234402722018699431486686894761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (247768914756511095992344770947411127635623551902526939601593925453391689222731587097731813677488481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79076420569689575728684594695425768345749889720908710084572381584041 : Int) * (42922235611725865612281 : Int) * (247768914756511095992344770947411127635623551902526939601593925453391689222731587097731813677488481 : Int) = (3394136755024141668991034771339510372960310027128383299478463127586849250534613289123207521 : Int) * 62450384115912846075061687155596642227999517234402722018699431486686894761 * 3967452214491305900438521 := rfl
  have hBridge15 : (q11EdgeS003G015082P07LogP3 * (q11EdgeS003G015082P07LogY ^ 2)) = N3.frac (3394136755024141668991034771339510372960310027128383299478463127586849250534613289123207521) (247768914756511095992344770947411127635623551902526939601593925453391689222731587097731813677488481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (247768914756511095992344770947411127635623551902526939601593925453391689222731587097731813677488481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (247768914756511095992344770947411127635623551902526939601593925453391689222731587097731813677488481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3394136755024141668991034771339510372960310027128383299478463127586849250534613289123207521 : Int) * 247768914756511095992344770947411127635623551902526939601593925453391689222731587097731813677488481 = (3394136755024141668991034771339510372960310027128383299478463127586849250534613289123207521 : Int) * 247768914756511095992344770947411127635623551902526939601593925453391689222731587097731813677488481 := rfl
  have hBridge19 : (q11EdgeS003G015082P07LogP3 * (q11EdgeS003G015082P07LogY ^ 2)) = q11EdgeS003G015082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P07LogY ^ 2) 3 q11EdgeS003G015082P07LogP3 q11EdgeS003G015082P07LogP4 q11EdgeS003G015082P07LogP3_exact hBridge19
theorem q11EdgeS003G015082P07LogP5_exact : (q11EdgeS003G015082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G015082P07LogP5 := by
  have hBridge1 : q11EdgeS003G015082P07LogP5 = N3.frac (145683937497564883863327012197626636987379025063405855830085295446328287022664149859760929866102206635877289165401) (983011329532827548475517625691074499032461944299888995047557083408064572276368456068471138360108150886082174563003826176601) := rfl
  have hBridge2 : q11EdgeS003G015082P07LogP4 = N3.frac (3394136755024141668991034771339510372960310027128383299478463127586849250534613289123207521) (247768914756511095992344770947411127635623551902526939601593925453391689222731587097731813677488481) := rfl
  have hBridge3 : q11EdgeS003G015082P07LogY = N3.frac (-207176822091) (1991846433461) := rfl
  have hInt4 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-207176822091 : Int) * (-207176822091 : Int) * (3967452214491305900438521 : Int) = (42922235611725865612281 : Int) * 1991846433461 * 1991846433461 := rfl
  have hBridge8 : (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogY) = N3.frac (42922235611725865612281) (3967452214491305900438521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P07LogY ^ 2) = (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogY) := pow_two q11EdgeS003G015082P07LogY
  have hBridge10 : (q11EdgeS003G015082P07LogY ^ 2) = N3.frac (42922235611725865612281) (3967452214491305900438521) := hBridge9.trans hBridge8
  have hInt11 : (247768914756511095992344770947411127635623551902526939601593925453391689222731587097731813677488481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (983011329532827548475517625691074499032461944299888995047557083408064572276368456068471138360108150886082174563003826176601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3394136755024141668991034771339510372960310027128383299478463127586849250534613289123207521 : Int) * (42922235611725865612281 : Int) * (983011329532827548475517625691074499032461944299888995047557083408064572276368456068471138360108150886082174563003826176601 : Int) = (145683937497564883863327012197626636987379025063405855830085295446328287022664149859760929866102206635877289165401 : Int) * 247768914756511095992344770947411127635623551902526939601593925453391689222731587097731813677488481 * 3967452214491305900438521 := rfl
  have hBridge15 : (q11EdgeS003G015082P07LogP4 * (q11EdgeS003G015082P07LogY ^ 2)) = N3.frac (145683937497564883863327012197626636987379025063405855830085295446328287022664149859760929866102206635877289165401) (983011329532827548475517625691074499032461944299888995047557083408064572276368456068471138360108150886082174563003826176601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (983011329532827548475517625691074499032461944299888995047557083408064572276368456068471138360108150886082174563003826176601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (983011329532827548475517625691074499032461944299888995047557083408064572276368456068471138360108150886082174563003826176601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (145683937497564883863327012197626636987379025063405855830085295446328287022664149859760929866102206635877289165401 : Int) * 983011329532827548475517625691074499032461944299888995047557083408064572276368456068471138360108150886082174563003826176601 = (145683937497564883863327012197626636987379025063405855830085295446328287022664149859760929866102206635877289165401 : Int) * 983011329532827548475517625691074499032461944299888995047557083408064572276368456068471138360108150886082174563003826176601 := rfl
  have hBridge19 : (q11EdgeS003G015082P07LogP4 * (q11EdgeS003G015082P07LogY ^ 2)) = q11EdgeS003G015082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P07LogY ^ 2) 4 q11EdgeS003G015082P07LogP4 q11EdgeS003G015082P07LogP5 q11EdgeS003G015082P07LogP4_exact hBridge19
theorem q11EdgeS003G015082P07LogP6_exact : (q11EdgeS003G015082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G015082P07LogP6 := by
  have hBridge1 : q11EdgeS003G015082P07LogP6 = N3.frac (6253080290114424644432750809259179926212406361362859155353084969763153816920428200436707259507069303073672868807995521016637284345889681) (3900050476225059509276778258330699685666330942233207798505886462746975650395265062622161690821447458492072276489159399337176135239295514104689247121) := rfl
  have hBridge2 : q11EdgeS003G015082P07LogP5 = N3.frac (145683937497564883863327012197626636987379025063405855830085295446328287022664149859760929866102206635877289165401) (983011329532827548475517625691074499032461944299888995047557083408064572276368456068471138360108150886082174563003826176601) := rfl
  have hBridge3 : q11EdgeS003G015082P07LogY = N3.frac (-207176822091) (1991846433461) := rfl
  have hInt4 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-207176822091 : Int) * (-207176822091 : Int) * (3967452214491305900438521 : Int) = (42922235611725865612281 : Int) * 1991846433461 * 1991846433461 := rfl
  have hBridge8 : (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogY) = N3.frac (42922235611725865612281) (3967452214491305900438521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P07LogY ^ 2) = (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogY) := pow_two q11EdgeS003G015082P07LogY
  have hBridge10 : (q11EdgeS003G015082P07LogY ^ 2) = N3.frac (42922235611725865612281) (3967452214491305900438521) := hBridge9.trans hBridge8
  have hInt11 : (983011329532827548475517625691074499032461944299888995047557083408064572276368456068471138360108150886082174563003826176601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3900050476225059509276778258330699685666330942233207798505886462746975650395265062622161690821447458492072276489159399337176135239295514104689247121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145683937497564883863327012197626636987379025063405855830085295446328287022664149859760929866102206635877289165401 : Int) * (42922235611725865612281 : Int) * (3900050476225059509276778258330699685666330942233207798505886462746975650395265062622161690821447458492072276489159399337176135239295514104689247121 : Int) = (6253080290114424644432750809259179926212406361362859155353084969763153816920428200436707259507069303073672868807995521016637284345889681 : Int) * 983011329532827548475517625691074499032461944299888995047557083408064572276368456068471138360108150886082174563003826176601 * 3967452214491305900438521 := rfl
  have hBridge15 : (q11EdgeS003G015082P07LogP5 * (q11EdgeS003G015082P07LogY ^ 2)) = N3.frac (6253080290114424644432750809259179926212406361362859155353084969763153816920428200436707259507069303073672868807995521016637284345889681) (3900050476225059509276778258330699685666330942233207798505886462746975650395265062622161690821447458492072276489159399337176135239295514104689247121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3900050476225059509276778258330699685666330942233207798505886462746975650395265062622161690821447458492072276489159399337176135239295514104689247121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3900050476225059509276778258330699685666330942233207798505886462746975650395265062622161690821447458492072276489159399337176135239295514104689247121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6253080290114424644432750809259179926212406361362859155353084969763153816920428200436707259507069303073672868807995521016637284345889681 : Int) * 3900050476225059509276778258330699685666330942233207798505886462746975650395265062622161690821447458492072276489159399337176135239295514104689247121 = (6253080290114424644432750809259179926212406361362859155353084969763153816920428200436707259507069303073672868807995521016637284345889681 : Int) * 3900050476225059509276778258330699685666330942233207798505886462746975650395265062622161690821447458492072276489159399337176135239295514104689247121 := rfl
  have hBridge19 : (q11EdgeS003G015082P07LogP5 * (q11EdgeS003G015082P07LogY ^ 2)) = q11EdgeS003G015082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P07LogY ^ 2) 5 q11EdgeS003G015082P07LogP5 q11EdgeS003G015082P07LogP6 q11EdgeS003G015082P07LogP5_exact hBridge19
def q11EdgeS003G015082P07LogPositive : QI := ⟨((266283684235 : Rat) / 549755813888), ((532567368473 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G015082P07LogPositive_exact : logPos q11EdgeS003G015082P07LogArgument q11EdgeS003G015082P07LogK = q11EdgeS003G015082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G015082P07LogArgument q11EdgeS003G015082P07LogK q11EdgeS003G015082P07LogDown q11EdgeS003G015082P07LogUp q11EdgeS003G015082P07LogY q11EdgeS003G015082P07LogH0 q11EdgeS003G015082P07LogP6 q11EdgeS003G015082P07LogPositive
    q11EdgeS003G015082P07LogDown_exact q11EdgeS003G015082P07LogUp_exact q11EdgeS003G015082P07LogY_exact q11EdgeS003G015082P07LogH0_exact q11EdgeS003G015082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P07LogDown = N3.frac (892334805685) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G015082P07LogUp = N3.frac (446167402843) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G015082P07LogY = N3.frac (-207176822091) (1991846433461) := rfl
  have hBridge7 : q11EdgeS003G015082P07LogH0 = N3.frac (379833088815295940114604058776624967427666679510448742387374303446734294489811760876076793897757386177617208214024108450481452) (378459361870138606163074285891063682127497848555457263093309477112104860326401855586361388268641638091141637206756473077991385) := rfl
  have hBridge8 : q11EdgeS003G015082P07LogP6 = N3.frac (6253080290114424644432750809259179926212406361362859155353084969763153816920428200436707259507069303073672868807995521016637284345889681) (3900050476225059509276778258330699685666330942233207798505886462746975650395265062622161690821447458492072276489159399337176135239295514104689247121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (892334805685 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 892334805684 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G015082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1991846433461 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1991846433460 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-207176822091 : Int) * 1 < (0 : Int) * 1991846433461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207176822090 rfl
  have hBridge16 : q11EdgeS003G015082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G015082P07LogY) = N3.frac (207176822091) (1991846433461) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-207176822091) (1991846433461))
  have hInt18 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (378459361870138606163074285891063682127497848555457263093309477112104860326401855586361388268641638091141637206756473077991385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (753832930150961557723645230107314667617282798321138260360416826436856876111787092384746310097134492578961194128074259152372405105933733485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-207176822091 : Int) * (379833088815295940114604058776624967427666679510448742387374303446734294489811760876076793897757386177617208214024108450481452 : Int) * (753832930150961557723645230107314667617282798321138260360416826436856876111787092384746310097134492578961194128074259152372405105933733485 : Int) = (-78692612265761568944637915236071337986190369572184954077163736669809119024464132795102396227409356440001382872456976567630285464299356132 : Int) * 1991846433461 * 378459361870138606163074285891063682127497848555457263093309477112104860326401855586361388268641638091141637206756473077991385 := rfl
  have hBridge22 : (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogH0) = N3.frac (-78692612265761568944637915236071337986190369572184954077163736669809119024464132795102396227409356440001382872456976567630285464299356132) (753832930150961557723645230107314667617282798321138260360416826436856876111787092384746310097134492578961194128074259152372405105933733485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (753832930150961557723645230107314667617282798321138260360416826436856876111787092384746310097134492578961194128074259152372405105933733485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (753832930150961557723645230107314667617282798321138260360416826436856876111787092384746310097134492578961194128074259152372405105933733485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-78692612265761568944637915236071337986190369572184954077163736669809119024464132795102396227409356440001382872456976567630285464299356132 : Int) * (753832930150961557723645230107314667617282798321138260360416826436856876111787092384746310097134492578961194128074259152372405105933733485 : Int) = (-157385224531523137889275830472142675972380739144369908154327473339618238048928265590204792454818712880002765744913953135260570928598712264 : Int) * 1 * 753832930150961557723645230107314667617282798321138260360416826436856876111787092384746310097134492578961194128074259152372405105933733485 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogH0)) = N3.frac (-157385224531523137889275830472142675972380739144369908154327473339618238048928265590204792454818712880002765744913953135260570928598712264) (753832930150961557723645230107314667617282798321138260360416826436856876111787092384746310097134492578961194128074259152372405105933733485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3900050476225059509276778258330699685666330942233207798505886462746975650395265062622161690821447458492072276489159399337176135239295514104689247121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7768301631386759358305433617364551480379155070576922571971241475436764490104019529905691584480765499563037001067967232199679332363554569547641697453681112315781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (207176822091 : Int) * (6253080290114424644432750809259179926212406361362859155353084969763153816920428200436707259507069303073672868807995521016637284345889681 : Int) * (7768301631386759358305433617364551480379155070576922571971241475436764490104019529905691584480765499563037001067967232199679332363554569547641697453681112315781 : Int) = (1295493302785774820592469948023625395081466220205069727523676615068627032735191138785414988408744265359701683406967671295988714110005765747649742971 : Int) * 1991846433461 * 3900050476225059509276778258330699685666330942233207798505886462746975650395265062622161690821447458492072276489159399337176135239295514104689247121 := rfl
  have hBridge32 : ((-q11EdgeS003G015082P07LogY) * q11EdgeS003G015082P07LogP6) = N3.frac (1295493302785774820592469948023625395081466220205069727523676615068627032735191138785414988408744265359701683406967671295988714110005765747649742971) (7768301631386759358305433617364551480379155070576922571971241475436764490104019529905691584480765499563037001067967232199679332363554569547641697453681112315781) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1991846433461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-207176822091 : Int) * (-207176822091 : Int) * (3967452214491305900438521 : Int) = (42922235611725865612281 : Int) * 1991846433461 * 1991846433461 := rfl
  have hBridge37 : (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogY) = N3.frac (42922235611725865612281) (3967452214491305900438521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G015082P07LogY ^ 2) = (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogY) := pow_two q11EdgeS003G015082P07LogY
  have hBridge39 : (q11EdgeS003G015082P07LogY ^ 2) = N3.frac (42922235611725865612281) (3967452214491305900438521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3967452214491305900438521 - (42922235611725865612281 : Int) * 1) * (3967452214491305900438521 : Int) = (3924529978879580034826240 : Int) * 1 * 3967452214491305900438521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G015082P07LogY ^ 2)) = N3.frac (3924529978879580034826240) (3967452214491305900438521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7768301631386759358305433617364551480379155070576922571971241475436764490104019529905691584480765499563037001067967232199679332363554569547641697453681112315781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3967452214491305900438521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7684259567387234009785383005911823069346614199559509474218832709554392974254114264509403916208383573383212025958796985501089423154144960751013133052493315440640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3924529978879580034826240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1295493302785774820592469948023625395081466220205069727523676615068627032735191138785414988408744265359701683406967671295988714110005765747649742971 : Int) * 3967452214491305900438521 * (7684259567387234009785383005911823069346614199559509474218832709554392974254114264509403916208383573383212025958796985501089423154144960751013133052493315440640 : Int) = (1295493302785774820592469948023625395081466220205069727523676615068627032735191138785414988408744265359701683406967671295988714110005765747649742971 : Int) * 7768301631386759358305433617364551480379155070576922571971241475436764490104019529905691584480765499563037001067967232199679332363554569547641697453681112315781 * (3924529978879580034826240 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G015082P07LogY) * q11EdgeS003G015082P07LogP6) / ((1 : Rat) - (q11EdgeS003G015082P07LogY ^ 2))) = N3.frac (1295493302785774820592469948023625395081466220205069727523676615068627032735191138785414988408744265359701683406967671295988714110005765747649742971) (7684259567387234009785383005911823069346614199559509474218832709554392974254114264509403916208383573383212025958796985501089423154144960751013133052493315440640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7684259567387234009785383005911823069346614199559509474218832709554392974254114264509403916208383573383212025958796985501089423154144960751013133052493315440640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3842129783693617004892691502955911534673307099779754737109416354777196487127057132254701958104191786691606012979398492750544711577072480375506566526246657720320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1295493302785774820592469948023625395081466220205069727523676615068627032735191138785414988408744265359701683406967671295988714110005765747649742971 : Int) * (3842129783693617004892691502955911534673307099779754737109416354777196487127057132254701958104191786691606012979398492750544711577072480375506566526246657720320 : Int) = (1295493302785774820592469948023625395081466220205069727523676615068627032735191138785414988408744265359701683406967671295988714110005765747649742971 : Int) * 1 * 7684259567387234009785383005911823069346614199559509474218832709554392974254114264509403916208383573383212025958796985501089423154144960751013133052493315440640 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G015082P07LogY) * q11EdgeS003G015082P07LogP6) / ((1 : Rat) - (q11EdgeS003G015082P07LogY ^ 2)))) = N3.frac (1295493302785774820592469948023625395081466220205069727523676615068627032735191138785414988408744265359701683406967671295988714110005765747649742971) (3842129783693617004892691502955911534673307099779754737109416354777196487127057132254701958104191786691606012979398492750544711577072480375506566526246657720320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G015082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G015082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G015082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G015082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((446167402843 : Int) * 1099511627776 - (892334805685 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G015082P07LogUp - q11EdgeS003G015082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (892334805685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (892334805685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (892334805685 : Int) = (1 : Int) * 1099511627776 * (892334805685 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G015082P07LogUp - q11EdgeS003G015082P07LogDown) / q11EdgeS003G015082P07LogDown) = N3.frac (1) (892334805685) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (753832930150961557723645230107314667617282798321138260360416826436856876111787092384746310097134492578961194128074259152372405105933733485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3842129783693617004892691502955911534673307099779754737109416354777196487127057132254701958104191786691606012979398492750544711577072480375506566526246657720320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (295843993344408509376737245727605188169844646683041114757425059317844129508783399183612050774022767575253662999413683941791942791434580988914005622520992644464640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-157385224531523137889275830472142675972380739144369908154327473339618238048928265590204792454818712880002765744913953135260570928598712264 : Int) * 3842129783693617004892691502955911534673307099779754737109416354777196487127057132254701958104191786691606012979398492750544711577072480375506566526246657720320 - (1295493302785774820592469948023625395081466220205069727523676615068627032735191138785414988408744265359701683406967671295988714110005765747649742971 : Int) * 753832930150961557723645230107314667617282798321138260360416826436856876111787092384746310097134492578961194128074259152372405105933733485) * (295843993344408509376737245727605188169844646683041114757425059317844129508783399183612050774022767575253662999413683941791942791434580988914005622520992644464640 : Int) = (-61766303190765399176480841162398762825842745551003130165529259987412521045278908683773325884200887036964349862985176435001949995244345933684291566119642729909503 : Int) * 753832930150961557723645230107314667617282798321138260360416826436856876111787092384746310097134492578961194128074259152372405105933733485 * 3842129783693617004892691502955911534673307099779754737109416354777196487127057132254701958104191786691606012979398492750544711577072480375506566526246657720320 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082P07LogY) * q11EdgeS003G015082P07LogP6) / ((1 : Rat) - (q11EdgeS003G015082P07LogY ^ 2))))) = N3.frac (-61766303190765399176480841162398762825842745551003130165529259987412521045278908683773325884200887036964349862985176435001949995244345933684291566119642729909503) (295843993344408509376737245727605188169844646683041114757425059317844129508783399183612050774022767575253662999413683941791942791434580988914005622520992644464640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G015082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (295843993344408509376737245727605188169844646683041114757425059317844129508783399183612050774022767575253662999413683941791942791434580988914005622520992644464640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (28213881811562395990060543606529730622276749294571029163115030223640835715177860182152943684961582906270376491490715402774042395728548144236946642162417664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-61766303190765399176480841162398762825842745551003130165529259987412521045278908683773325884200887036964349862985176435001949995244345933684291566119642729909503 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 295843993344408509376737245727605188169844646683041114757425059317844129508783399183612050774022767575253662999413683941791942791434580988914005622520992644464640) * (28213881811562395990060543606529730622276749294571029163115030223640835715177860182152943684961582906270376491490715402774042395728548144236946642162417664000000000000000000000 : Int) = (13665878933096559930649170851179380835371654579507955645407944075533184122200860952218476295369194653508020149751362552941490062878646436409994301107990888358049369392197982513 : Int) * 295843993344408509376737245727605188169844646683041114757425059317844129508783399183612050774022767575253662999413683941791942791434580988914005622520992644464640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082P07LogY) * q11EdgeS003G015082P07LogP6) / ((1 : Rat) - (q11EdgeS003G015082P07LogY ^ 2))))) + ((q11EdgeS003G015082P07LogK : Rat) * L2.lo)) = N3.frac (13665878933096559930649170851179380835371654579507955645407944075533184122200860952218476295369194653508020149751362552941490062878646436409994301107990888358049369392197982513) (28213881811562395990060543606529730622276749294571029163115030223640835715177860182152943684961582906270376491490715402774042395728548144236946642162417664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (753832930150961557723645230107314667617282798321138260360416826436856876111787092384746310097134492578961194128074259152372405105933733485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3842129783693617004892691502955911534673307099779754737109416354777196487127057132254701958104191786691606012979398492750544711577072480375506566526246657720320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (295843993344408509376737245727605188169844646683041114757425059317844129508783399183612050774022767575253662999413683941791942791434580988914005622520992644464640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-157385224531523137889275830472142675972380739144369908154327473339618238048928265590204792454818712880002765744913953135260570928598712264 : Int) * 3842129783693617004892691502955911534673307099779754737109416354777196487127057132254701958104191786691606012979398492750544711577072480375506566526246657720320 + (1295493302785774820592469948023625395081466220205069727523676615068627032735191138785414988408744265359701683406967671295988714110005765747649742971 : Int) * 753832930150961557723645230107314667617282798321138260360416826436856876111787092384746310097134492578961194128074259152372405105933733485) * (295843993344408509376737245727605188169844646683041114757425059317844129508783399183612050774022767575253662999413683941791942791434580988914005622520992644464640 : Int) = (-61766303190565893207851831840027522453847107240160584367617679249373874846558340120732106448827933128749403246119782375757276973864763671711350678194504669491969 : Int) * 753832930150961557723645230107314667617282798321138260360416826436856876111787092384746310097134492578961194128074259152372405105933733485 * 3842129783693617004892691502955911534673307099779754737109416354777196487127057132254701958104191786691606012979398492750544711577072480375506566526246657720320 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082P07LogY) * q11EdgeS003G015082P07LogP6) / ((1 : Rat) - (q11EdgeS003G015082P07LogY ^ 2))))) = N3.frac (-61766303190565893207851831840027522453847107240160584367617679249373874846558340120732106448827933128749403246119782375757276973864763671711350678194504669491969) (295843993344408509376737245727605188169844646683041114757425059317844129508783399183612050774022767575253662999413683941791942791434580988914005622520992644464640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (295843993344408509376737245727605188169844646683041114757425059317844129508783399183612050774022767575253662999413683941791942791434580988914005622520992644464640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (892334805685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (59168798668881701875347449145521037633968929336608222951485011863568825901756679836722410154804553515050732599882736788358388558286916197782801124504198528892928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-61766303190565893207851831840027522453847107240160584367617679249373874846558340120732106448827933128749403246119782375757276973864763671711350678194504669491969 : Int) * 892334805685 + (1 : Int) * 295843993344408509376737245727605188169844646683041114757425059317844129508783399183612050774022767575253662999413683941791942791434580988914005622520992644464640) * (59168798668881701875347449145521037633968929336608222951485011863568825901756679836722410154804553515050732599882736788358388558286916197782801124504198528892928 : Int) = (-12353260638046870795802251531865958430599850917363627353125759925983732185209792138231636538110522745022863848375261321970103741836886314410256592197262429316045 : Int) * 295843993344408509376737245727605188169844646683041114757425059317844129508783399183612050774022767575253662999413683941791942791434580988914005622520992644464640 * 892334805685 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082P07LogY) * q11EdgeS003G015082P07LogP6) / ((1 : Rat) - (q11EdgeS003G015082P07LogY ^ 2))))) + ((q11EdgeS003G015082P07LogUp - q11EdgeS003G015082P07LogDown) / q11EdgeS003G015082P07LogDown)) = N3.frac (-12353260638046870795802251531865958430599850917363627353125759925983732185209792138231636538110522745022863848375261321970103741836886314410256592197262429316045) (59168798668881701875347449145521037633968929336608222951485011863568825901756679836722410154804553515050732599882736788358388558286916197782801124504198528892928) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G015082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (59168798668881701875347449145521037633968929336608222951485011863568825901756679836722410154804553515050732599882736788358388558286916197782801124504198528892928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (28213881811562395990060543606529730622276749294571029163115030223640835715177860182152943684961582906270376491490715402774042395728548144236946642162417664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-12353260638046870795802251531865958430599850917363627353125759925983732185209792138231636538110522745022863848375261321970103741836886314410256592197262429316045 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 59168798668881701875347449145521037633968929336608222951485011863568825901756679836722410154804553515050732599882736788358388558286916197782801124504198528892928) * (28213881811562395990060543606529730622276749294571029163115030223640835715177860182152943684961582906270376491490715402774042395728548144236946642162417664000000000000000000000 : Int) = (13665878933147204347245147441947563511898699658730882604261694781650518605727793959643115741928819965458097461446737289033741358832332964193845976897324724371670890924497118927 : Int) * 59168798668881701875347449145521037633968929336608222951485011863568825901756679836722410154804553515050732599882736788358388558286916197782801124504198528892928 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082P07LogY) * q11EdgeS003G015082P07LogP6) / ((1 : Rat) - (q11EdgeS003G015082P07LogY ^ 2))))) + ((q11EdgeS003G015082P07LogUp - q11EdgeS003G015082P07LogDown) / q11EdgeS003G015082P07LogDown)) + ((q11EdgeS003G015082P07LogK : Rat) * L2.hi)) = N3.frac (13665878933147204347245147441947563511898699658730882604261694781650518605727793959643115741928819965458097461446737289033741358832332964193845976897324724371670890924497118927) (28213881811562395990060543606529730622276749294571029163115030223640835715177860182152943684961582906270376491490715402774042395728548144236946642162417664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (28213881811562395990060543606529730622276749294571029163115030223640835715177860182152943684961582906270376491490715402774042395728548144236946642162417664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (532567368470 : Int) * 28213881811562395990060543606529730622276749294571029163115030223640835715177860182152943684961582906270376491490715402774042395728548144236946642162417664000000000000000000000 ≤ (13665878933096559930649170851179380835371654579507955645407944075533184122200860952218476295369194653508020149751362552941490062878646436409994301107990888358049369392197982513 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11363157899383530457750725343402672769575265924699215942151310041522889987586152539758462926650473134766272765560819205261882018761838361889016370010495972585915507331813081088 rfl
  have hInt115 : (13665878933096559930649170851179380835371654579507955645407944075533184122200860952218476295369194653508020149751362552941490062878646436409994301107990888358049369392197982513 : Int) * 1099511627776 < ((532567368470 : Int)+1) * 28213881811562395990060543606529730622276749294571029163115030223640835715177860182152943684961582906270376491490715402774042395728548144236946642162417664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16850723912178865532309818263127057852701483369871813220963720182117945727591707642394480758311109771504103725929896197512160376966709782347930272151921691414084492668186918911 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082P07LogY) * q11EdgeS003G015082P07LogP6) / ((1 : Rat) - (q11EdgeS003G015082P07LogY ^ 2))))) + ((q11EdgeS003G015082P07LogK : Rat) * L2.lo))) = N3.frac (532567368470) 1099511627776 := root129_rdn_cert (532567368470 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (28213881811562395990060543606529730622276749294571029163115030223640835715177860182152943684961582906270376491490715402774042395728548144236946642162417664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((532567368473 : Int)-1) * 28213881811562395990060543606529730622276749294571029163115030223640835715177860182152943684961582906270376491490715402774042395728548144236946642162417664000000000000000000000 < (13665878933147204347245147441947563511898699658730882604261694781650518605727793959643115741928819965458097461446737289033741358832332964193845976897324724371670890924497118927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10619519205466828725545187067919013068753065043997971621901088427195587087598843712125965339608597153453118113677028114197193698968948007490978779696910693349972745648028516351 rfl
  have hInt119 : (13665878933147204347245147441947563511898699658730882604261694781650518605727793959643115741928819965458097461446737289033741358832332964193845976897324724371670890924497118927 : Int) * 1099511627776 ≤ (532567368473 : Int) * 28213881811562395990060543606529730622276749294571029163115030223640835715177860182152943684961582906270376491490715402774042395728548144236946642162417664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17594362606095567264515356538610717553523684250573057541213941796445248627579016470026978345352985752817258377813687288576848696759600136745967862465506970650027254351971483648 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082P07LogY) * q11EdgeS003G015082P07LogP6) / ((1 : Rat) - (q11EdgeS003G015082P07LogY ^ 2))))) + ((q11EdgeS003G015082P07LogUp - q11EdgeS003G015082P07LogDown) / q11EdgeS003G015082P07LogDown)) + ((q11EdgeS003G015082P07LogK : Rat) * L2.hi))) = N3.frac (532567368473) 1099511627776 := root129_rup_cert (532567368473 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G015082P07LogPositive.lo = N3.frac (266283684235) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G015082P07LogPositive.hi = N3.frac (532567368473) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (532567368470 : Int) * 549755813888 = (266283684235 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082P07LogY) * q11EdgeS003G015082P07LogP6) / ((1 : Rat) - (q11EdgeS003G015082P07LogY ^ 2))))) + ((q11EdgeS003G015082P07LogK : Rat) * L2.lo))) = q11EdgeS003G015082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (532567368473 : Int) * 1099511627776 = (532567368473 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G015082P07LogY * q11EdgeS003G015082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082P07LogY) * q11EdgeS003G015082P07LogP6) / ((1 : Rat) - (q11EdgeS003G015082P07LogY ^ 2))))) + ((q11EdgeS003G015082P07LogUp - q11EdgeS003G015082P07LogDown) / q11EdgeS003G015082P07LogDown)) + ((q11EdgeS003G015082P07LogK : Rat) * L2.hi))) = q11EdgeS003G015082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G015082P07LogValue : QI := ⟨((266283684235 : Rat) / 549755813888), ((532567368473 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G015082P07LogValue_exact : logI q11EdgeS003G015082P07LogArgument = q11EdgeS003G015082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G015082P07LogArgument q11EdgeS003G015082P07LogK q11EdgeS003G015082P07LogPositive q11EdgeS003G015082P07LogValue q11EdgeS003G015082P07LogK_exact q11EdgeS003G015082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P07LogArgument = N3.frac (652987998634064886244943611763281703434649) (402297373542746268289077209272411781640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (402297373542746268289077209272411781640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402297373542746268289077209272411781640624 rfl
  have hInt7 : (0 : Int) * 402297373542746268289077209272411781640625 < (652987998634064886244943611763281703434649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 652987998634064886244943611763281703434648 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G015082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G015082P07LogPositive.lo = N3.frac (266283684235) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G015082P07LogPositive.hi = N3.frac (532567368473) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G015082P07LogValue.lo = N3.frac (266283684235) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G015082P07LogValue.hi = N3.frac (532567368473) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (266283684235 : Int) * 549755813888 = (266283684235 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G015082P07LogPositive.lo = q11EdgeS003G015082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (532567368473 : Int) * 1099511627776 = (532567368473 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G015082P07LogPositive.hi = q11EdgeS003G015082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G015082P07AtanMagnitude : Rat := ((789054960919718158907 : Rat) / 174299361106250000000)
def q11EdgeS003G015082P07AtanReduced : Rat := ((174299361106250000000 : Rat) / 789054960919718158907)
def q11EdgeS003G015082P07AtanRatio : Rat := ((-91857516494718158907 : Rat) / 3330519204785122635628)
def q11EdgeS003G015082P07AtanDown : Rat := ((-30325123885 : Rat) / 1099511627776)
def q11EdgeS003G015082P07AtanUp : Rat := ((-7581280971 : Rat) / 274877906944)
def q11EdgeS003G015082P07AtanIndex : Nat := 1
theorem q11EdgeS003G015082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G015082P07AtanArgument = q11EdgeS003G015082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G015082P07AtanArgument = N3.frac (789054960919718158907) (174299361106250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (174299361106250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174299361106249999999 rfl
  have hInt5 : (0 : Int) * 174299361106250000000 ≤ (789054960919718158907 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 789054960919718158907 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G015082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G015082P07AtanMagnitude = N3.frac (789054960919718158907) (174299361106250000000) := rfl
  have hInt8 : (174299361106250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (174299361106250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (789054960919718158907 : Int) * 174299361106250000000 = (789054960919718158907 : Int) * 174299361106250000000 := rfl
  have hBridge11 : q11EdgeS003G015082P07AtanArgument = q11EdgeS003G015082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G015082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G015082P07AtanMagnitude = q11EdgeS003G015082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G015082P07AtanMagnitude = N3.frac (789054960919718158907) (174299361106250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (174299361106250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174299361106249999999 rfl
  have hInt5 : (1 : Int) * 174299361106250000000 < (789054960919718158907 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 614755599813468158906 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G015082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (174299361106250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (789054960919718158907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (789054960919718158907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 174299361106250000000 * (789054960919718158907 : Int) = (174299361106250000000 : Int) * 1 * (789054960919718158907 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G015082P07AtanMagnitude) = N3.frac (174299361106250000000) (789054960919718158907) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G015082P07AtanReduced = N3.frac (174299361106250000000) (789054960919718158907) := rfl
  have hInt14 : (789054960919718158907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (789054960919718158907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (174299361106250000000 : Int) * 789054960919718158907 = (174299361106250000000 : Int) * 789054960919718158907 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G015082P07AtanMagnitude) = q11EdgeS003G015082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G015082P07AtanIndex_exact : atIdx q11EdgeS003G015082P07AtanReduced = q11EdgeS003G015082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G015082P07AtanReduced = N3.frac (174299361106250000000) (789054960919718158907) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (789054960919718158907 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 789054960919718158906 rfl
  have hInt12 : (1 : Int) * 789054960919718158907 ≤ (174299361106250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 605339927930281841093 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G015082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (789054960919718158907 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 789054960919718158906 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (174299361106250000000 : Int) * 8 < (3 : Int) * 789054960919718158907 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 972769993909154476720 rfl
  have hBridge25 : q11EdgeS003G015082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G015082P07AtanIndex]
theorem q11EdgeS003G015082P07AtanRatio_exact : (q11EdgeS003G015082P07AtanReduced - (q11EdgeS003G015082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G015082P07AtanReduced * ((q11EdgeS003G015082P07AtanIndex : Rat) / 4)) = q11EdgeS003G015082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G015082P07AtanReduced = N3.frac (174299361106250000000) (789054960919718158907) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G015082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G015082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G015082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G015082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (789054960919718158907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3156219843678872635628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((174299361106250000000 : Int) * 4 - (1 : Int) * 789054960919718158907) * (3156219843678872635628 : Int) = (-91857516494718158907 : Int) * 789054960919718158907 * 4 := rfl
  have hBridge16 : (q11EdgeS003G015082P07AtanReduced - ((q11EdgeS003G015082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-91857516494718158907) (3156219843678872635628) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (789054960919718158907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (789054960919718158907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (174299361106250000000 : Int) * (1 : Int) * (789054960919718158907 : Int) = (43574840276562500000 : Int) * 789054960919718158907 * 4 := rfl
  have hBridge22 : (q11EdgeS003G015082P07AtanReduced * ((q11EdgeS003G015082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (43574840276562500000) (789054960919718158907) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (789054960919718158907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (789054960919718158907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 789054960919718158907 + (43574840276562500000 : Int) * 1) * (789054960919718158907 : Int) = (832629801196280658907 : Int) * 1 * 789054960919718158907 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G015082P07AtanReduced * ((q11EdgeS003G015082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (832629801196280658907) (789054960919718158907) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3156219843678872635628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (789054960919718158907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3330519204785122635628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (832629801196280658907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-91857516494718158907 : Int) * 789054960919718158907 * (3330519204785122635628 : Int) = (-91857516494718158907 : Int) * 3156219843678872635628 * (832629801196280658907 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G015082P07AtanReduced - ((q11EdgeS003G015082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G015082P07AtanReduced * ((q11EdgeS003G015082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-91857516494718158907) (3330519204785122635628) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G015082P07AtanRatio = N3.frac (-91857516494718158907) (3330519204785122635628) := rfl
  have hInt35 : (3330519204785122635628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3330519204785122635628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-91857516494718158907 : Int) * 3330519204785122635628 = (-91857516494718158907 : Int) * 3330519204785122635628 := rfl
  have hBridge38 : ((q11EdgeS003G015082P07AtanReduced - ((q11EdgeS003G015082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G015082P07AtanReduced * ((q11EdgeS003G015082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G015082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G015082P07AtanDown_exact : rdn q11EdgeS003G015082P07AtanRatio = q11EdgeS003G015082P07AtanDown := by
  have hBridge1 : q11EdgeS003G015082P07AtanRatio = N3.frac (-91857516494718158907) (3330519204785122635628) := rfl
  have hInt2 : 0 < (3330519204785122635628 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-30325123885 : Int) * 3330519204785122635628 ≤ (-91857516494718158907 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1912196124155411773948 rfl
  have hInt4 : (-91857516494718158907 : Int) * 1099511627776 < ((-30325123885 : Int)+1) * 3330519204785122635628 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1418323080629710861679 rfl
  have hBridge5 : (rdn q11EdgeS003G015082P07AtanRatio) = N3.frac (-30325123885) 1099511627776 := root129_rdn_cert (-30325123885 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G015082P07AtanDown = N3.frac (-30325123885) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-30325123885 : Int) * 1099511627776 = (-30325123885 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G015082P07AtanRatio) = q11EdgeS003G015082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G015082P07AtanUp_exact : rup q11EdgeS003G015082P07AtanRatio = q11EdgeS003G015082P07AtanUp := by
  have hBridge1 : q11EdgeS003G015082P07AtanRatio = N3.frac (-91857516494718158907) (3330519204785122635628) := rfl
  have hInt2 : 0 < (3330519204785122635628 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-30325123884 : Int)-1) * 3330519204785122635628 < (-91857516494718158907 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1912196124155411773947 rfl
  have hInt4 : (-91857516494718158907 : Int) * 1099511627776 ≤ (-30325123884 : Int) * 3330519204785122635628 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1418323080629710861680 rfl
  have hBridge5 : (rup q11EdgeS003G015082P07AtanRatio) = N3.frac (-30325123884) 1099511627776 := root129_rup_cert (-30325123884 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G015082P07AtanUp = N3.frac (-7581280971) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-30325123884 : Int) * 274877906944 = (-7581280971 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G015082P07AtanRatio) = q11EdgeS003G015082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G015082P07AtanH0 : Rat := ((255577946202244156167962880030805364795323704517024199770503396937744553416621398493407484946449643776693953939406884730799 : Rat) / (99 * 2 ^ 400))
def q11EdgeS003G015082P07AtanH1 : Rat := ((70455418302930599958590273520203389368345002317069523076569841990082826040919797358819437421594153 : Rat) / (99 * 2 ^ 320))
def q11EdgeS003G015082P07AtanH2 : Rat := ((174822874469604094633537828467509410236087810158879713388672038394730688699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G015082P07AtanH3 : Rat := ((144603111080937169931003288160728093644676862858799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G015082P07AtanH4 : Rat := ((13289907497513155544328911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G015082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G015082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G015082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G015082P07AtanP1 : Rat := ((919613138640597493225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G015082P07AtanP2 : Rat := ((845688324760410786289517128426153920900625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G015082P07AtanP3 : Rat := ((777706094644630282239919071395040280035922133668195309335765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G015082P07AtanP4 : Rat := ((715188742636070023395632402121455424722765713155178270994283411108976149211125390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G015082P07AtanP5 : Rat := ((657696964335978861917997064262198699469014874579422777174653953578197298004811483465092517765523916015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G015082P07AtanP6 : Rat := ((604826769647402634165398264562205535677493423587365477562074303539703416270354535524119374019106000294475762209644804931640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G015082P07AtanH6_exact : hsum (-q11EdgeS003G015082P07AtanDown ^ 2) 6 0 = q11EdgeS003G015082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G015082P07AtanDown = N3.frac (-30325123885) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30325123885 : Int) * (-30325123885 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (919613138640597493225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P07AtanDown * q11EdgeS003G015082P07AtanDown) = N3.frac (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P07AtanDown ^ 2) = (q11EdgeS003G015082P07AtanDown * q11EdgeS003G015082P07AtanDown) := pow_two q11EdgeS003G015082P07AtanDown
  have hBridge8 : (q11EdgeS003G015082P07AtanDown ^ 2) = N3.frac (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P07AtanDown ^ 2)) = N3.frac (-919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G015082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G015082P07AtanH5_exact : hsum (-q11EdgeS003G015082P07AtanDown ^ 2) 5 1 = q11EdgeS003G015082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G015082P07AtanDown = N3.frac (-30325123885) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30325123885 : Int) * (-30325123885 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (919613138640597493225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P07AtanDown * q11EdgeS003G015082P07AtanDown) = N3.frac (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P07AtanDown ^ 2) = (q11EdgeS003G015082P07AtanDown * q11EdgeS003G015082P07AtanDown) := pow_two q11EdgeS003G015082P07AtanDown
  have hBridge8 : (q11EdgeS003G015082P07AtanDown ^ 2) = N3.frac (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P07AtanDown ^ 2)) = N3.frac (-919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-919613138640597493225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P07AtanDown ^ 2)) * q11EdgeS003G015082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G015082P07AtanDown ^ 2)) * q11EdgeS003G015082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G015082P07AtanDown ^ 2)) * q11EdgeS003G015082P07AtanH6)) = q11EdgeS003G015082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P07AtanDown ^ 2) 5 0 q11EdgeS003G015082P07AtanH6 q11EdgeS003G015082P07AtanH5 q11EdgeS003G015082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_de87b2f1696497fb : q11EdgeS003G015082P07AtanH4 = N3.frac (13289907497513155544328911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G015082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P07AtanH4_exact : hsum (-q11EdgeS003G015082P07AtanDown ^ 2) 4 2 = q11EdgeS003G015082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G015082P07AtanDown = N3.frac (-30325123885) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30325123885 : Int) * (-30325123885 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (919613138640597493225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P07AtanDown * q11EdgeS003G015082P07AtanDown) = N3.frac (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P07AtanDown ^ 2) = (q11EdgeS003G015082P07AtanDown * q11EdgeS003G015082P07AtanDown) := pow_two q11EdgeS003G015082P07AtanDown
  have hBridge8 : (q11EdgeS003G015082P07AtanDown ^ 2) = N3.frac (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P07AtanDown ^ 2)) = N3.frac (-919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P07AtanH4 = N3.frac (13289907497513155544328911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_de87b2f1696497fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-919613138640597493225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-919613138640597493225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P07AtanDown ^ 2)) * q11EdgeS003G015082P07AtanH5) = N3.frac (-919613138640597493225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-919613138640597493225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13289907497513155544328911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G015082P07AtanDown ^ 2)) * q11EdgeS003G015082P07AtanH5)) = N3.frac (13289907497513155544328911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13289907497513155544328911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13289907497513155544328911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G015082P07AtanDown ^ 2)) * q11EdgeS003G015082P07AtanH5)) = q11EdgeS003G015082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P07AtanDown ^ 2) 4 1 q11EdgeS003G015082P07AtanH5 q11EdgeS003G015082P07AtanH4 q11EdgeS003G015082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d89f117e8a8c6a21 : q11EdgeS003G015082P07AtanH3 = N3.frac (144603111080937169931003288160728093644676862858799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G015082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P07AtanH3_exact : hsum (-q11EdgeS003G015082P07AtanDown ^ 2) 3 3 = q11EdgeS003G015082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G015082P07AtanDown = N3.frac (-30325123885) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30325123885 : Int) * (-30325123885 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (919613138640597493225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P07AtanDown * q11EdgeS003G015082P07AtanDown) = N3.frac (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P07AtanDown ^ 2) = (q11EdgeS003G015082P07AtanDown * q11EdgeS003G015082P07AtanDown) := pow_two q11EdgeS003G015082P07AtanDown
  have hBridge8 : (q11EdgeS003G015082P07AtanDown ^ 2) = N3.frac (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P07AtanDown ^ 2)) = N3.frac (-919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P07AtanH3 = N3.frac (144603111080937169931003288160728093644676862858799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d89f117e8a8c6a21
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P07AtanH4 = N3.frac (13289907497513155544328911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_de87b2f1696497fb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-919613138640597493225 : Int) * (13289907497513155544328911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-12221573546031281594501468311989328751494127975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P07AtanDown ^ 2)) * q11EdgeS003G015082P07AtanH4) = N3.frac (-12221573546031281594501468311989328751494127975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-12221573546031281594501468311989328751494127975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144603111080937169931003288160728093644676862858799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G015082P07AtanDown ^ 2)) * q11EdgeS003G015082P07AtanH4)) = N3.frac (144603111080937169931003288160728093644676862858799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144603111080937169931003288160728093644676862858799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144603111080937169931003288160728093644676862858799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G015082P07AtanDown ^ 2)) * q11EdgeS003G015082P07AtanH4)) = q11EdgeS003G015082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P07AtanDown ^ 2) 3 2 q11EdgeS003G015082P07AtanH4 q11EdgeS003G015082P07AtanH3 q11EdgeS003G015082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a383b8828bde2d5a : q11EdgeS003G015082P07AtanH2 = N3.frac (174822874469604094633537828467509410236087810158879713388672038394730688699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G015082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P07AtanH2_exact : hsum (-q11EdgeS003G015082P07AtanDown ^ 2) 2 4 = q11EdgeS003G015082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G015082P07AtanDown = N3.frac (-30325123885) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30325123885 : Int) * (-30325123885 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (919613138640597493225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P07AtanDown * q11EdgeS003G015082P07AtanDown) = N3.frac (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P07AtanDown ^ 2) = (q11EdgeS003G015082P07AtanDown * q11EdgeS003G015082P07AtanDown) := pow_two q11EdgeS003G015082P07AtanDown
  have hBridge8 : (q11EdgeS003G015082P07AtanDown ^ 2) = N3.frac (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P07AtanDown ^ 2)) = N3.frac (-919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P07AtanH2 = N3.frac (174822874469604094633537828467509410236087810158879713388672038394730688699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a383b8828bde2d5a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P07AtanH3 = N3.frac (144603111080937169931003288160728093644676862858799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d89f117e8a8c6a21
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-919613138640597493225 : Int) * (144603111080937169931003288160728093644676862858799 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-18996988691190799041724821207904566166619126361312693073395106647733825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P07AtanDown ^ 2)) * q11EdgeS003G015082P07AtanH3) = N3.frac (-18996988691190799041724821207904566166619126361312693073395106647733825) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-18996988691190799041724821207904566166619126361312693073395106647733825 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174822874469604094633537828467509410236087810158879713388672038394730688699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G015082P07AtanDown ^ 2)) * q11EdgeS003G015082P07AtanH3)) = N3.frac (174822874469604094633537828467509410236087810158879713388672038394730688699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174822874469604094633537828467509410236087810158879713388672038394730688699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174822874469604094633537828467509410236087810158879713388672038394730688699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G015082P07AtanDown ^ 2)) * q11EdgeS003G015082P07AtanH3)) = q11EdgeS003G015082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P07AtanDown ^ 2) 2 3 q11EdgeS003G015082P07AtanH3 q11EdgeS003G015082P07AtanH2 q11EdgeS003G015082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e23a69b068adc227 : q11EdgeS003G015082P07AtanH1 = N3.frac (70455418302930599958590273520203389368345002317069523076569841990082826040919797358819437421594153) (((99 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G015082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P07AtanH1_exact : hsum (-q11EdgeS003G015082P07AtanDown ^ 2) 1 5 = q11EdgeS003G015082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G015082P07AtanDown = N3.frac (-30325123885) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30325123885 : Int) * (-30325123885 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (919613138640597493225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P07AtanDown * q11EdgeS003G015082P07AtanDown) = N3.frac (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P07AtanDown ^ 2) = (q11EdgeS003G015082P07AtanDown * q11EdgeS003G015082P07AtanDown) := pow_two q11EdgeS003G015082P07AtanDown
  have hBridge8 : (q11EdgeS003G015082P07AtanDown ^ 2) = N3.frac (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P07AtanDown ^ 2)) = N3.frac (-919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P07AtanH1 = N3.frac (70455418302930599958590273520203389368345002317069523076569841990082826040919797358819437421594153) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e23a69b068adc227
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P07AtanH2 = N3.frac (174822874469604094633537828467509410236087810158879713388672038394730688699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a383b8828bde2d5a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-919613138640597493225 : Int) * (174822874469604094633537828467509410236087810158879713388672038394730688699 : Int) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (-32153882459432760445442783391830413544246920700018331682531068050424909841340791938311447312855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P07AtanDown ^ 2)) * q11EdgeS003G015082P07AtanH2) = N3.frac (-32153882459432760445442783391830413544246920700018331682531068050424909841340791938311447312855) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 320 : Nat) : Int) + (-32153882459432760445442783391830413544246920700018331682531068050424909841340791938311447312855 : Int) * 3) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (70455418302930599958590273520203389368345002317069523076569841990082826040919797358819437421594153 : Int) * 3 * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G015082P07AtanDown ^ 2)) * q11EdgeS003G015082P07AtanH2)) = N3.frac (70455418302930599958590273520203389368345002317069523076569841990082826040919797358819437421594153) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (70455418302930599958590273520203389368345002317069523076569841990082826040919797358819437421594153 : Int) * ((99 * 2 ^ 320 : Nat) : Int) = (70455418302930599958590273520203389368345002317069523076569841990082826040919797358819437421594153 : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G015082P07AtanDown ^ 2)) * q11EdgeS003G015082P07AtanH2)) = q11EdgeS003G015082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P07AtanDown ^ 2) 1 4 q11EdgeS003G015082P07AtanH2 q11EdgeS003G015082P07AtanH1 q11EdgeS003G015082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_63f5c051436a303d : q11EdgeS003G015082P07AtanH0 = N3.frac (255577946202244156167962880030805364795323704517024199770503396937744553416621398493407484946449643776693953939406884730799) (((99 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G015082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P07AtanH0_exact : hsum (-q11EdgeS003G015082P07AtanDown ^ 2) 0 6 = q11EdgeS003G015082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G015082P07AtanDown = N3.frac (-30325123885) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30325123885 : Int) * (-30325123885 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (919613138640597493225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P07AtanDown * q11EdgeS003G015082P07AtanDown) = N3.frac (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P07AtanDown ^ 2) = (q11EdgeS003G015082P07AtanDown * q11EdgeS003G015082P07AtanDown) := pow_two q11EdgeS003G015082P07AtanDown
  have hBridge8 : (q11EdgeS003G015082P07AtanDown ^ 2) = N3.frac (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P07AtanDown ^ 2)) = N3.frac (-919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P07AtanH0 = N3.frac (255577946202244156167962880030805364795323704517024199770503396937744553416621398493407484946449643776693953939406884730799) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_63f5c051436a303d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P07AtanH1 = N3.frac (70455418302930599958590273520203389368345002317069523076569841990082826040919797358819437421594153) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e23a69b068adc227
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-919613138640597493225 : Int) * (70455418302930599958590273520203389368345002317069523076569841990082826040919797358819437421594153 : Int) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (-64791728359794207973117997492810763317168973068927999731879359779561163045879774927405028284001535460460085895117113425 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P07AtanDown ^ 2)) * q11EdgeS003G015082P07AtanH1) = N3.frac (-64791728359794207973117997492810763317168973068927999731879359779561163045879774927405028284001535460460085895117113425) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 400 : Nat) : Int) + (-64791728359794207973117997492810763317168973068927999731879359779561163045879774927405028284001535460460085895117113425 : Int) * 1) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (255577946202244156167962880030805364795323704517024199770503396937744553416621398493407484946449643776693953939406884730799 : Int) * 1 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G015082P07AtanDown ^ 2)) * q11EdgeS003G015082P07AtanH1)) = N3.frac (255577946202244156167962880030805364795323704517024199770503396937744553416621398493407484946449643776693953939406884730799) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (255577946202244156167962880030805364795323704517024199770503396937744553416621398493407484946449643776693953939406884730799 : Int) * ((99 * 2 ^ 400 : Nat) : Int) = (255577946202244156167962880030805364795323704517024199770503396937744553416621398493407484946449643776693953939406884730799 : Int) * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G015082P07AtanDown ^ 2)) * q11EdgeS003G015082P07AtanH1)) = q11EdgeS003G015082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P07AtanDown ^ 2) 0 5 q11EdgeS003G015082P07AtanH1 q11EdgeS003G015082P07AtanH0 q11EdgeS003G015082P07AtanH1_exact hBridge33
theorem q11EdgeS003G015082P07AtanP0_exact : (q11EdgeS003G015082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G015082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G015082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G015082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_677d98dae375af3c : q11EdgeS003G015082P07AtanP1 = N3.frac (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G015082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P07AtanP1_exact : (q11EdgeS003G015082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G015082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G015082P07AtanP1 = N3.frac (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_677d98dae375af3c
  have hBridge2 : q11EdgeS003G015082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G015082P07AtanDown = N3.frac (-30325123885) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30325123885 : Int) * (-30325123885 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (919613138640597493225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P07AtanDown * q11EdgeS003G015082P07AtanDown) = N3.frac (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P07AtanDown ^ 2) = (q11EdgeS003G015082P07AtanDown * q11EdgeS003G015082P07AtanDown) := pow_two q11EdgeS003G015082P07AtanDown
  have hBridge10 : (q11EdgeS003G015082P07AtanDown ^ 2) = N3.frac (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (919613138640597493225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (919613138640597493225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P07AtanP0 * (q11EdgeS003G015082P07AtanDown ^ 2)) = N3.frac (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (919613138640597493225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (919613138640597493225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P07AtanP0 * (q11EdgeS003G015082P07AtanDown ^ 2)) = q11EdgeS003G015082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P07AtanDown ^ 2) 0 q11EdgeS003G015082P07AtanP0 q11EdgeS003G015082P07AtanP1 q11EdgeS003G015082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1bfec63ffd52f1ec : q11EdgeS003G015082P07AtanP2 = N3.frac (845688324760410786289517128426153920900625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G015082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P07AtanP2_exact : (q11EdgeS003G015082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G015082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G015082P07AtanP2 = N3.frac (845688324760410786289517128426153920900625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1bfec63ffd52f1ec
  have hBridge2 : q11EdgeS003G015082P07AtanP1 = N3.frac (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_677d98dae375af3c
  have hBridge3 : q11EdgeS003G015082P07AtanDown = N3.frac (-30325123885) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30325123885 : Int) * (-30325123885 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (919613138640597493225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P07AtanDown * q11EdgeS003G015082P07AtanDown) = N3.frac (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P07AtanDown ^ 2) = (q11EdgeS003G015082P07AtanDown * q11EdgeS003G015082P07AtanDown) := pow_two q11EdgeS003G015082P07AtanDown
  have hBridge10 : (q11EdgeS003G015082P07AtanDown ^ 2) = N3.frac (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (919613138640597493225 : Int) * (919613138640597493225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (845688324760410786289517128426153920900625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P07AtanP1 * (q11EdgeS003G015082P07AtanDown ^ 2)) = N3.frac (845688324760410786289517128426153920900625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (845688324760410786289517128426153920900625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (845688324760410786289517128426153920900625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P07AtanP1 * (q11EdgeS003G015082P07AtanDown ^ 2)) = q11EdgeS003G015082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P07AtanDown ^ 2) 1 q11EdgeS003G015082P07AtanP1 q11EdgeS003G015082P07AtanP2 q11EdgeS003G015082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b751de046b7a9991 : q11EdgeS003G015082P07AtanP3 = N3.frac (777706094644630282239919071395040280035922133668195309335765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G015082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P07AtanP3_exact : (q11EdgeS003G015082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G015082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G015082P07AtanP3 = N3.frac (777706094644630282239919071395040280035922133668195309335765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b751de046b7a9991
  have hBridge2 : q11EdgeS003G015082P07AtanP2 = N3.frac (845688324760410786289517128426153920900625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1bfec63ffd52f1ec
  have hBridge3 : q11EdgeS003G015082P07AtanDown = N3.frac (-30325123885) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30325123885 : Int) * (-30325123885 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (919613138640597493225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P07AtanDown * q11EdgeS003G015082P07AtanDown) = N3.frac (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P07AtanDown ^ 2) = (q11EdgeS003G015082P07AtanDown * q11EdgeS003G015082P07AtanDown) := pow_two q11EdgeS003G015082P07AtanDown
  have hBridge10 : (q11EdgeS003G015082P07AtanDown ^ 2) = N3.frac (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (845688324760410786289517128426153920900625 : Int) * (919613138640597493225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (777706094644630282239919071395040280035922133668195309335765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P07AtanP2 * (q11EdgeS003G015082P07AtanDown ^ 2)) = N3.frac (777706094644630282239919071395040280035922133668195309335765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (777706094644630282239919071395040280035922133668195309335765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (777706094644630282239919071395040280035922133668195309335765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P07AtanP2 * (q11EdgeS003G015082P07AtanDown ^ 2)) = q11EdgeS003G015082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P07AtanDown ^ 2) 2 q11EdgeS003G015082P07AtanP2 q11EdgeS003G015082P07AtanP3 q11EdgeS003G015082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_648b1f75193ff460 : q11EdgeS003G015082P07AtanP4 = N3.frac (715188742636070023395632402121455424722765713155178270994283411108976149211125390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G015082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P07AtanP4_exact : (q11EdgeS003G015082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G015082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G015082P07AtanP4 = N3.frac (715188742636070023395632402121455424722765713155178270994283411108976149211125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_648b1f75193ff460
  have hBridge2 : q11EdgeS003G015082P07AtanP3 = N3.frac (777706094644630282239919071395040280035922133668195309335765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b751de046b7a9991
  have hBridge3 : q11EdgeS003G015082P07AtanDown = N3.frac (-30325123885) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30325123885 : Int) * (-30325123885 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (919613138640597493225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P07AtanDown * q11EdgeS003G015082P07AtanDown) = N3.frac (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P07AtanDown ^ 2) = (q11EdgeS003G015082P07AtanDown * q11EdgeS003G015082P07AtanDown) := pow_two q11EdgeS003G015082P07AtanDown
  have hBridge10 : (q11EdgeS003G015082P07AtanDown ^ 2) = N3.frac (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (777706094644630282239919071395040280035922133668195309335765625 : Int) * (919613138640597493225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (715188742636070023395632402121455424722765713155178270994283411108976149211125390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P07AtanP3 * (q11EdgeS003G015082P07AtanDown ^ 2)) = N3.frac (715188742636070023395632402121455424722765713155178270994283411108976149211125390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (715188742636070023395632402121455424722765713155178270994283411108976149211125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (715188742636070023395632402121455424722765713155178270994283411108976149211125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P07AtanP3 * (q11EdgeS003G015082P07AtanDown ^ 2)) = q11EdgeS003G015082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P07AtanDown ^ 2) 3 q11EdgeS003G015082P07AtanP3 q11EdgeS003G015082P07AtanP4 q11EdgeS003G015082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d382eedd1a8dc228 : q11EdgeS003G015082P07AtanP5 = N3.frac (657696964335978861917997064262198699469014874579422777174653953578197298004811483465092517765523916015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G015082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P07AtanP5_exact : (q11EdgeS003G015082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G015082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G015082P07AtanP5 = N3.frac (657696964335978861917997064262198699469014874579422777174653953578197298004811483465092517765523916015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d382eedd1a8dc228
  have hBridge2 : q11EdgeS003G015082P07AtanP4 = N3.frac (715188742636070023395632402121455424722765713155178270994283411108976149211125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_648b1f75193ff460
  have hBridge3 : q11EdgeS003G015082P07AtanDown = N3.frac (-30325123885) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30325123885 : Int) * (-30325123885 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (919613138640597493225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P07AtanDown * q11EdgeS003G015082P07AtanDown) = N3.frac (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P07AtanDown ^ 2) = (q11EdgeS003G015082P07AtanDown * q11EdgeS003G015082P07AtanDown) := pow_two q11EdgeS003G015082P07AtanDown
  have hBridge10 : (q11EdgeS003G015082P07AtanDown ^ 2) = N3.frac (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (715188742636070023395632402121455424722765713155178270994283411108976149211125390625 : Int) * (919613138640597493225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (657696964335978861917997064262198699469014874579422777174653953578197298004811483465092517765523916015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P07AtanP4 * (q11EdgeS003G015082P07AtanDown ^ 2)) = N3.frac (657696964335978861917997064262198699469014874579422777174653953578197298004811483465092517765523916015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (657696964335978861917997064262198699469014874579422777174653953578197298004811483465092517765523916015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (657696964335978861917997064262198699469014874579422777174653953578197298004811483465092517765523916015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P07AtanP4 * (q11EdgeS003G015082P07AtanDown ^ 2)) = q11EdgeS003G015082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P07AtanDown ^ 2) 4 q11EdgeS003G015082P07AtanP4 q11EdgeS003G015082P07AtanP5 q11EdgeS003G015082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d81f40689d6cae17 : q11EdgeS003G015082P07AtanP6 = N3.frac (604826769647402634165398264562205535677493423587365477562074303539703416270354535524119374019106000294475762209644804931640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G015082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P07AtanP6_exact : (q11EdgeS003G015082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G015082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G015082P07AtanP6 = N3.frac (604826769647402634165398264562205535677493423587365477562074303539703416270354535524119374019106000294475762209644804931640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d81f40689d6cae17
  have hBridge2 : q11EdgeS003G015082P07AtanP5 = N3.frac (657696964335978861917997064262198699469014874579422777174653953578197298004811483465092517765523916015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d382eedd1a8dc228
  have hBridge3 : q11EdgeS003G015082P07AtanDown = N3.frac (-30325123885) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30325123885 : Int) * (-30325123885 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (919613138640597493225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P07AtanDown * q11EdgeS003G015082P07AtanDown) = N3.frac (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P07AtanDown ^ 2) = (q11EdgeS003G015082P07AtanDown * q11EdgeS003G015082P07AtanDown) := pow_two q11EdgeS003G015082P07AtanDown
  have hBridge10 : (q11EdgeS003G015082P07AtanDown ^ 2) = N3.frac (919613138640597493225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (657696964335978861917997064262198699469014874579422777174653953578197298004811483465092517765523916015625 : Int) * (919613138640597493225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (604826769647402634165398264562205535677493423587365477562074303539703416270354535524119374019106000294475762209644804931640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P07AtanP5 * (q11EdgeS003G015082P07AtanDown ^ 2)) = N3.frac (604826769647402634165398264562205535677493423587365477562074303539703416270354535524119374019106000294475762209644804931640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (604826769647402634165398264562205535677493423587365477562074303539703416270354535524119374019106000294475762209644804931640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (604826769647402634165398264562205535677493423587365477562074303539703416270354535524119374019106000294475762209644804931640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P07AtanP5 * (q11EdgeS003G015082P07AtanDown ^ 2)) = q11EdgeS003G015082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P07AtanDown ^ 2) 5 q11EdgeS003G015082P07AtanP5 q11EdgeS003G015082P07AtanP6 q11EdgeS003G015082P07AtanP5_exact hBridge19
def q11EdgeS003G015082P07AtanSeries : QI := ⟨((-121806079497155595787257121681844851866702421018591280387655457468285958347371023121526757831203959515782598813168559775304875811176960399599951882499674509495 : Rat) / (1287 * 2 ^ 520)), ((-121806079493137905399368833229789411387349490864356682722711590052771414773220435669247232655426992824497055068599570631408014341423337404723772999244561084233 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS003G015082P07AtanShifted : QI := ⟨((457947970402498107462822861017921190154804491541655325772085930296606036670056009282586302827940885198120896618807373384797134079133992036467047789546549383263652552252366557 : Rat) / (613689422607421875 * 2 ^ 520)), ((457947970404413891534136377177285668829948036922558737034392921228497944188462525321600794506564919140518623632443142826474533629817232382979820770146309794454058767162237219 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS003G015082P07AtanPositive : QI := ⟨((2850819597947085669890573426803485539302828079353430771235290268296161649266494853622485769450561845357578065795821584946415354293001638389463575226798682226043786908858621661 : Rat) / (613689422607421875 * 2 ^ 520)), ((2850819597949001453972419077243755854444739062583876982769854305011197117745063859638349571619117919680312714331515951013725731749865303264448504730334828889383277661287309603 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS003G015082P07AtanValue : QI := ⟨((372017343901 : Rat) / 274877906944), ((744034687803 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_fb9a00f0999fd56b : q11EdgeS003G015082P07AtanSeries.lo = N3.frac (-121806079497155595787257121681844851866702421018591280387655457468285958347371023121526757831203959515782598813168559775304875811176960399599951882499674509495) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_88307ade5fa2a431 : q11EdgeS003G015082P07AtanSeries.hi = N3.frac (-121806079493137905399368833229789411387349490864356682722711590052771414773220435669247232655426992824497055068599570631408014341423337404723772999244561084233) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P07AtanSeries_exact : atser q11EdgeS003G015082P07AtanRatio = q11EdgeS003G015082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G015082P07AtanRatio q11EdgeS003G015082P07AtanDown q11EdgeS003G015082P07AtanUp q11EdgeS003G015082P07AtanH0 q11EdgeS003G015082P07AtanP6 q11EdgeS003G015082P07AtanSeries
    q11EdgeS003G015082P07AtanDown_exact q11EdgeS003G015082P07AtanUp_exact q11EdgeS003G015082P07AtanH0_exact q11EdgeS003G015082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P07AtanDown = N3.frac (-30325123885) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G015082P07AtanUp = N3.frac (-7581280971) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G015082P07AtanH0 = N3.frac (255577946202244156167962880030805364795323704517024199770503396937744553416621398493407484946449643776693953939406884730799) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_63f5c051436a303d
  have hBridge7 : q11EdgeS003G015082P07AtanP6 = N3.frac (604826769647402634165398264562205535677493423587365477562074303539703416270354535524119374019106000294475762209644804931640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d81f40689d6cae17
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-30325123885 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30325123884 rfl
  have hBridge11 : q11EdgeS003G015082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (-30325123885 : Int) * (255577946202244156167962880030805364795323704517024199770503396937744553416621398493407484946449643776693953939406884730799 : Int) * (((99 * 2 ^ 440 : Nat) : Int) : Int) = (-7750432880856919300810761205015565303740809008155892949583504080950433214843043927454534336787358038442363428942997562883394550034115 : Int) * 1099511627776 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G015082P07AtanDown * q11EdgeS003G015082P07AtanH0) = N3.frac (-7750432880856919300810761205015565303740809008155892949583504080950433214843043927454534336787358038442363428942997562883394550034115) (((99 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G015082P07AtanDown) = N3.frac (30325123885) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-30325123885) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (30325123885 : Int) * (604826769647402634165398264562205535677493423587365477562074303539703416270354535524119374019106000294475762209644804931640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (18341446718521842649541035953212888158252775476559639227842091032416600114556225942640553422658039815876823970137280051398660909423828125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G015082P07AtanDown) * q11EdgeS003G015082P07AtanP6) = N3.frac (18341446718521842649541035953212888158252775476559639227842091032416600114556225942640553422658039815876823970137280051398660909423828125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (18341446718521842649541035953212888158252775476559639227842091032416600114556225942640553422658039815876823970137280051398660909423828125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (18341446718521842649541035953212888158252775476559639227842091032416600114556225942640553422658039815876823970137280051398660909423828125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G015082P07AtanDown) * q11EdgeS003G015082P07AtanP6) / (13 : Rat)) = N3.frac (18341446718521842649541035953212888158252775476559639227842091032416600114556225942640553422658039815876823970137280051398660909423828125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt33 : ((-7750432880856919300810761205015565303740809008155892949583504080950433214843043927454534336787358038442363428942997562883394550034115 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (18341446718521842649541035953212888158252775476559639227842091032416600114556225942640553422658039815876823970137280051398660909423828125 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (-121806079497155595787257121681844851866702421018591280387655457468285958347371023121526757831203959515782598813168559775304875811176960399599951882499674509495 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G015082P07AtanDown * q11EdgeS003G015082P07AtanH0) - (((-q11EdgeS003G015082P07AtanDown) * q11EdgeS003G015082P07AtanP6) / (13 : Rat))) = N3.frac (-121806079497155595787257121681844851866702421018591280387655457468285958347371023121526757831203959515782598813168559775304875811176960399599951882499674509495) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt38 : ((-7750432880856919300810761205015565303740809008155892949583504080950433214843043927454534336787358038442363428942997562883394550034115 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (18341446718521842649541035953212888158252775476559639227842091032416600114556225942640553422658039815876823970137280051398660909423828125 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (-121806079497155595783625515231577527022093295899855128532321407923927149780258289097108271008521826779139769235482267891761264665089778949423017022433756540745 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G015082P07AtanDown * q11EdgeS003G015082P07AtanH0) + (((-q11EdgeS003G015082P07AtanDown) * q11EdgeS003G015082P07AtanP6) / (13 : Rat))) = N3.frac (-121806079497155595783625515231577527022093295899855128532321407923927149780258289097108271008521826779139769235482267891761264665089778949423017022433756540745) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-7581280971 : Int) * 1099511627776 - (-30325123885 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G015082P07AtanUp - q11EdgeS003G015082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt48 : ((-121806079497155595783625515231577527022093295899855128532321407923927149780258289097108271008521826779139769235482267891761264665089778949423017022433756540745 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 520 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (-121806079493137905399368833229789411387349490864356682722711590052771414773220435669247232655426992824497055068599570631408014341423337404723772999244561084233 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G015082P07AtanDown * q11EdgeS003G015082P07AtanH0) + (((-q11EdgeS003G015082P07AtanDown) * q11EdgeS003G015082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G015082P07AtanUp - q11EdgeS003G015082P07AtanDown)) = N3.frac (-121806079493137905399368833229789411387349490864356682722711590052771414773220435669247232655426992824497055068599570631408014341423337404723772999244561084233) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G015082P07AtanSeries.lo = N3.frac (-121806079497155595787257121681844851866702421018591280387655457468285958347371023121526757831203959515782598813168559775304875811176960399599951882499674509495) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb9a00f0999fd56b
  have hBridge53 : q11EdgeS003G015082P07AtanSeries.hi = N3.frac (-121806079493137905399368833229789411387349490864356682722711590052771414773220435669247232655426992824497055068599570631408014341423337404723772999244561084233) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88307ade5fa2a431
  have hInt54 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt56 : (-121806079497155595787257121681844851866702421018591280387655457468285958347371023121526757831203959515782598813168559775304875811176960399599951882499674509495 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (-121806079497155595787257121681844851866702421018591280387655457468285958347371023121526757831203959515782598813168559775304875811176960399599951882499674509495 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G015082P07AtanDown * q11EdgeS003G015082P07AtanH0) - (((-q11EdgeS003G015082P07AtanDown) * q11EdgeS003G015082P07AtanP6) / (13 : Rat))) = q11EdgeS003G015082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt60 : (-121806079493137905399368833229789411387349490864356682722711590052771414773220435669247232655426992824497055068599570631408014341423337404723772999244561084233 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (-121806079493137905399368833229789411387349490864356682722711590052771414773220435669247232655426992824497055068599570631408014341423337404723772999244561084233 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G015082P07AtanDown * q11EdgeS003G015082P07AtanH0) + (((-q11EdgeS003G015082P07AtanDown) * q11EdgeS003G015082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G015082P07AtanUp - q11EdgeS003G015082P07AtanDown)) = q11EdgeS003G015082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_dd7e224b3ceabff6 : q11EdgeS003G015082P07AtanShifted.lo = N3.frac (457947970402498107462822861017921190154804491541655325772085930296606036670056009282586302827940885198120896618807373384797134079133992036467047789546549383263652552252366557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ff376eecf08038ad : q11EdgeS003G015082P07AtanShifted.hi = N3.frac (457947970404413891534136377177285668829948036922558737034392921228497944188462525321600794506564919140518623632443142826474533629817232382979820770146309794454058767162237219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P07AtanShifted_exact : atanS q11EdgeS003G015082P07AtanReduced = q11EdgeS003G015082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G015082P07AtanReduced q11EdgeS003G015082P07AtanRatio q11EdgeS003G015082P07AtanIndex q11EdgeS003G015082P07AtanSeries q11EdgeS003G015082P07AtanShifted
    q11EdgeS003G015082P07AtanIndex_exact q11EdgeS003G015082P07AtanRatio_exact q11EdgeS003G015082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G015082P07AtanSeries.lo = N3.frac (-121806079497155595787257121681844851866702421018591280387655457468285958347371023121526757831203959515782598813168559775304875811176960399599951882499674509495) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb9a00f0999fd56b
  have hBridge9 : q11EdgeS003G015082P07AtanSeries.hi = N3.frac (-121806079493137905399368833229789411387349490864356682722711590052771414773220435669247232655426992824497055068599570631408014341423337404723772999244561084233) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88307ade5fa2a431
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (-121806079497155595787257121681844851866702421018591280387655457468285958347371023121526757831203959515782598813168559775304875811176960399599951882499674509495 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (457947970402498107462822861017921190154804491541655325772085930296606036670056009282586302827940885198120896618807373384797134079133992036467047789546549383263652552252366557 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G015082P07AtanSeries.lo) = N3.frac (457947970402498107462822861017921190154804491541655325772085930296606036670056009282586302827940885198120896618807373384797134079133992036467047789546549383263652552252366557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (-121806079493137905399368833229789411387349490864356682722711590052771414773220435669247232655426992824497055068599570631408014341423337404723772999244561084233 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (457947970404413891534136377177285668829948036922558737034392921228497944188462525321600794506564919140518623632443142826474533629817232382979820770146309794454058767162237219 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G015082P07AtanSeries.hi) = N3.frac (457947970404413891534136377177285668829948036922558737034392921228497944188462525321600794506564919140518623632443142826474533629817232382979820770146309794454058767162237219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G015082P07AtanShifted.lo = N3.frac (457947970402498107462822861017921190154804491541655325772085930296606036670056009282586302827940885198120896618807373384797134079133992036467047789546549383263652552252366557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd7e224b3ceabff6
  have hBridge21 : q11EdgeS003G015082P07AtanShifted.hi = N3.frac (457947970404413891534136377177285668829948036922558737034392921228497944188462525321600794506564919140518623632443142826474533629817232382979820770146309794454058767162237219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff376eecf08038ad
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (457947970402498107462822861017921190154804491541655325772085930296606036670056009282586302827940885198120896618807373384797134079133992036467047789546549383263652552252366557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (457947970402498107462822861017921190154804491541655325772085930296606036670056009282586302827940885198120896618807373384797134079133992036467047789546549383263652552252366557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G015082P07AtanSeries.lo) = q11EdgeS003G015082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (457947970404413891534136377177285668829948036922558737034392921228497944188462525321600794506564919140518623632443142826474533629817232382979820770146309794454058767162237219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (457947970404413891534136377177285668829948036922558737034392921228497944188462525321600794506564919140518623632443142826474533629817232382979820770146309794454058767162237219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G015082P07AtanSeries.hi) = q11EdgeS003G015082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G015082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1759c4f5f0874e28 : q11EdgeS003G015082P07AtanPositive.lo = N3.frac (2850819597947085669890573426803485539302828079353430771235290268296161649266494853622485769450561845357578065795821584946415354293001638389463575226798682226043786908858621661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a0b1c419e7ef7e04 : q11EdgeS003G015082P07AtanPositive.hi = N3.frac (2850819597949001453972419077243755854444739062583876982769854305011197117745063859638349571619117919680312714331515951013725731749865303264448504730334828889383277661287309603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P07AtanPositive_exact : atanP q11EdgeS003G015082P07AtanMagnitude = q11EdgeS003G015082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G015082P07AtanMagnitude q11EdgeS003G015082P07AtanReduced q11EdgeS003G015082P07AtanShifted q11EdgeS003G015082P07AtanPositive
    q11EdgeS003G015082P07AtanReduced_exact q11EdgeS003G015082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P07AtanMagnitude = N3.frac (789054960919718158907) (174299361106250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (174299361106250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174299361106249999999 rfl
  have hInt7 : (1 : Int) * 174299361106250000000 < (789054960919718158907 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 614755599813468158906 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G015082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G015082P07AtanShifted.lo = N3.frac (457947970402498107462822861017921190154804491541655325772085930296606036670056009282586302827940885198120896618807373384797134079133992036467047789546549383263652552252366557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd7e224b3ceabff6
  have hBridge24 : q11EdgeS003G015082P07AtanShifted.hi = N3.frac (457947970404413891534136377177285668829948036922558737034392921228497944188462525321600794506564919140518623632443142826474533629817232382979820770146309794454058767162237219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff376eecf08038ad
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (457947970404413891534136377177285668829948036922558737034392921228497944188462525321600794506564919140518623632443142826474533629817232382979820770146309794454058767162237219 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2850819597947085669890573426803485539302828079353430771235290268296161649266494853622485769450561845357578065795821584946415354293001638389463575226798682226043786908858621661 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G015082P07AtanShifted.hi) = N3.frac (2850819597947085669890573426803485539302828079353430771235290268296161649266494853622485769450561845357578065795821584946415354293001638389463575226798682226043786908858621661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (457947970402498107462822861017921190154804491541655325772085930296606036670056009282586302827940885198120896618807373384797134079133992036467047789546549383263652552252366557 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2850819597949001453972419077243755854444739062583876982769854305011197117745063859638349571619117919680312714331515951013725731749865303264448504730334828889383277661287309603 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G015082P07AtanShifted.lo) = N3.frac (2850819597949001453972419077243755854444739062583876982769854305011197117745063859638349571619117919680312714331515951013725731749865303264448504730334828889383277661287309603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G015082P07AtanPositive.lo = N3.frac (2850819597947085669890573426803485539302828079353430771235290268296161649266494853622485769450561845357578065795821584946415354293001638389463575226798682226043786908858621661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1759c4f5f0874e28
  have hBridge46 : q11EdgeS003G015082P07AtanPositive.hi = N3.frac (2850819597949001453972419077243755854444739062583876982769854305011197117745063859638349571619117919680312714331515951013725731749865303264448504730334828889383277661287309603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0b1c419e7ef7e04
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2850819597947085669890573426803485539302828079353430771235290268296161649266494853622485769450561845357578065795821584946415354293001638389463575226798682226043786908858621661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2850819597947085669890573426803485539302828079353430771235290268296161649266494853622485769450561845357578065795821584946415354293001638389463575226798682226043786908858621661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G015082P07AtanShifted.hi) = q11EdgeS003G015082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2850819597949001453972419077243755854444739062583876982769854305011197117745063859638349571619117919680312714331515951013725731749865303264448504730334828889383277661287309603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2850819597949001453972419077243755854444739062583876982769854305011197117745063859638349571619117919680312714331515951013725731749865303264448504730334828889383277661287309603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G015082P07AtanShifted.lo) = q11EdgeS003G015082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G015082P07AtanValue_exact : atanI q11EdgeS003G015082P07AtanArgument = q11EdgeS003G015082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G015082P07AtanArgument q11EdgeS003G015082P07AtanMagnitude q11EdgeS003G015082P07AtanPositive q11EdgeS003G015082P07AtanValue
    q11EdgeS003G015082P07AtanMagnitude_exact q11EdgeS003G015082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P07AtanArgument = N3.frac (789054960919718158907) (174299361106250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (174299361106250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174299361106249999999 rfl
  have hInt7 : (0 : Int) * 174299361106250000000 ≤ (789054960919718158907 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 789054960919718158907 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G015082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G015082P07AtanPositive.lo = N3.frac (2850819597947085669890573426803485539302828079353430771235290268296161649266494853622485769450561845357578065795821584946415354293001638389463575226798682226043786908858621661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1759c4f5f0874e28
  have hBridge10 : q11EdgeS003G015082P07AtanPositive.hi = N3.frac (2850819597949001453972419077243755854444739062583876982769854305011197117745063859638349571619117919680312714331515951013725731749865303264448504730334828889383277661287309603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0b1c419e7ef7e04
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1488069375604 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (2850819597947085669890573426803485539302828079353430771235290268296161649266494853622485769450561845357578065795821584946415354293001638389463575226798682226043786908858621661 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1515710692316832893144514187085061267754375634619645543752085847608821492050680868526069065635693075951095593467788497837182101102440471910539221776035900810422456737842855936 rfl
  have hInt13 : (2850819597947085669890573426803485539302828079353430771235290268296161649266494853622485769450561845357578065795821584946415354293001638389463575226798682226043786908858621661 : Int) * 1099511627776 < ((1488069375604 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 590716163864334400208973382823498786697033522009066648280412147761040605935727207541315238776026249175499987768296407857249203484836778519277685727727555189577543262157144063 rfl
  have hBridge14 : (rdn q11EdgeS003G015082P07AtanPositive.lo) = N3.frac (1488069375604) 1099511627776 := root129_rdn_cert (1488069375604 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1488069375606 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2850819597949001453972419077243755854444739062583876982769854305011197117745063859638349571619117919680312714331515951013725731749865303264448504730334828889383277661287309603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1515710710433126325758131880311546824303519445171864246777663652685105369709018393524212763346383926021067285332556291955894186918798603382358480135346986116188161206206332927 rfl
  have hInt17 : (2850819597949001453972419077243755854444739062583876982769854305011197117745063859638349571619117919680312714331515951013725731749865303264448504730334828889383277661287309603 : Int) * 1099511627776 ≤ (1488069375606 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 590716145748040967595355689597013230147889711456847945254834342684756728277389682543171541065335399105528295903528613738537117668478647047458427368416469883811838793793667072 rfl
  have hBridge18 : (rup q11EdgeS003G015082P07AtanPositive.hi) = N3.frac (1488069375606) 1099511627776 := root129_rup_cert (1488069375606 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G015082P07AtanValue.lo = N3.frac (372017343901) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G015082P07AtanValue.hi = N3.frac (744034687803) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1488069375604 : Int) * 274877906944 = (372017343901 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G015082P07AtanPositive.lo) = q11EdgeS003G015082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1488069375606 : Int) * 549755813888 = (744034687803 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G015082P07AtanPositive.hi) = q11EdgeS003G015082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G015082P07 : EV := ⟨⟨((-313820317153 : Rat) / 549755813888), ((-627640634303 : Rat) / 1099511627776)⟩, ⟨((266283684235 : Rat) / 1099511627776), ((532567368473 : Rat) / 2199023255552)⟩, ⟨((372017343901 : Rat) / 274877906944), ((744034687803 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G015082P07AtU_exact : edge q11EdgeS003G015082P07U q11EdgeS003G015082Y = q11EdgeS003G015082P07 := by
  refine q11Edge082_exact q11EdgeS003G015082P07U q11EdgeS003G015082Y q11EdgeS003G015082P07LogArgument q11EdgeS003G015082P07AtanArgument q11EdgeS003G015082P07LogValue q11EdgeS003G015082P07AtanValue q11EdgeS003G015082P07
    q11EdgeS003G015082P07LogArgument_exact q11EdgeS003G015082P07AtanArgument_exact q11EdgeS003G015082P07LogValue_exact q11EdgeS003G015082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P07U = N3.frac (789054960919718158907) (634269164899844605625) := rfl
  have hBridge5 : q11EdgeS003G015082Y = N3.frac (278878977770000000) (1014830663839751369) := rfl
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
  have hInt17 : 0 < (634269164899844605625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 634269164899844605624 rfl
  have hInt18 : (0 : Int) * 634269164899844605625 ≤ (789054960919718158907 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 789054960919718158907 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G015082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1014830663839751369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1014830663839751368 rfl
  have hInt22 : (0 : Int) * 1014830663839751369 ≤ (278878977770000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 278878977770000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G015082P07LogValue.lo = N3.frac (266283684235) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G015082P07LogValue.hi = N3.frac (532567368473) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (266283684235 : Int) * (1099511627776 : Int) = (266283684235 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P07LogValue.lo) = N3.frac (266283684235) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (532567368473 : Int) * (2199023255552 : Int) = (532567368473 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P07LogValue.hi) = N3.frac (532567368473) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G015082P07AtanValue.lo = N3.frac (372017343901) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G015082P07AtanValue.hi = N3.frac (744034687803) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((266283684235 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-833227943541 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P07LogValue.lo) - (1 : Rat)) = N3.frac (-833227943541) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (634269164899844605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (697386321947152306340196515840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (789054960919718158907 : Int) * (-833227943541 : Int) * (697386321947152306340196515840000 : Int) = (-657462642427960883543394262269687 : Int) * 634269164899844605625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P07LogValue.lo) - (1 : Rat))) = N3.frac (-657462642427960883543394262269687) (697386321947152306340196515840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2179332256084850957313114112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (278878977770000000 : Int) * (372017343901 : Int) * (2179332256084850957313114112 : Int) = (810529817029854875631015625 : Int) * 1014830663839751369 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G015082Y * q11EdgeS003G015082P07AtanValue.lo) = N3.frac (810529817029854875631015625) (2179332256084850957313114112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (697386321947152306340196515840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2179332256084850957313114112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (697386321947152306340196515840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-657462642427960883543394262269687 : Int) * 2179332256084850957313114112 + (810529817029854875631015625 : Int) * 697386321947152306340196515840000) * (697386321947152306340196515840000 : Int) = (-398093100978407323341469262269687 : Int) * 697386321947152306340196515840000 * 2179332256084850957313114112 := rfl
  have hBridge57 : ((q11EdgeS003G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P07AtanValue.lo)) = N3.frac (-398093100978407323341469262269687) (697386321947152306340196515840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((532567368473 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1666455887079 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1666455887079) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (634269164899844605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1394772643894304612680393031680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (789054960919718158907 : Int) * (-1666455887079 : Int) * (1394772643894304612680393031680000 : Int) = (-1314925284853554602204029370062653 : Int) * 634269164899844605625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1314925284853554602204029370062653) (1394772643894304612680393031680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4358664512169701914626228224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (278878977770000000 : Int) * (744034687803 : Int) * (4358664512169701914626228224 : Int) = (1621059634061888493275859375 : Int) * 1014830663839751369 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G015082Y * q11EdgeS003G015082P07AtanValue.hi) = N3.frac (1621059634061888493275859375) (4358664512169701914626228224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1394772643894304612680393031680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4358664512169701914626228224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1394772643894304612680393031680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1314925284853554602204029370062653 : Int) * 4358664512169701914626228224 + (1621059634061888493275859375 : Int) * 1394772643894304612680393031680000) * (1394772643894304612680393031680000 : Int) = (-796186201953750284355754370062653 : Int) * 1394772643894304612680393031680000 * 4358664512169701914626228224 := rfl
  have hBridge77 : ((q11EdgeS003G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P07AtanValue.hi)) = N3.frac (-796186201953750284355754370062653) (1394772643894304612680393031680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (697386321947152306340196515840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-627640634306 : Int) * 697386321947152306340196515840000 ≤ (-398093100978407323341469262269687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74828246613738584895362735013888 rfl
  have hInt80 : (-398093100978407323341469262269687 : Int) * 1099511627776 < ((-627640634306 : Int)+1) * 697386321947152306340196515840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 622558075333413721444833780826111 rfl
  have hBridge81 : (rdn ((q11EdgeS003G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P07AtanValue.lo))) = N3.frac (-627640634306) 1099511627776 := root129_rdn_cert (-627640634306 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1394772643894304612680393031680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-627640634303 : Int)-1) * 1394772643894304612680393031680000 < (-796186201953750284355754370062653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 729413215896569127643683615670271 rfl
  have hInt84 : (-796186201953750284355754370062653 : Int) * 1099511627776 ≤ (-627640634303 : Int) * 1394772643894304612680393031680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 665359427997735485036709416009728 rfl
  have hBridge85 : (rup ((q11EdgeS003G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P07AtanValue.hi))) = N3.frac (-627640634303) 1099511627776 := root129_rup_cert (-627640634303 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G015082P07.g.lo = N3.frac (-313820317153) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-627640634306 : Int) * 549755813888 = (-313820317153 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P07AtanValue.lo))) = q11EdgeS003G015082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G015082P07.g.hi = N3.frac (-627640634303) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-627640634303 : Int) * 1099511627776 = (-627640634303 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P07AtanValue.hi))) = q11EdgeS003G015082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G015082P07.l.lo = N3.frac (266283684235) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (266283684235 : Int) * 1099511627776 = (266283684235 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P07LogValue.lo) = q11EdgeS003G015082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G015082P07.l.hi = N3.frac (532567368473) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (532567368473 : Int) * 2199023255552 = (532567368473 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P07LogValue.hi) = q11EdgeS003G015082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G015082P07.a.lo = N3.frac (372017343901) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (372017343901 : Int) * 274877906944 = (372017343901 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G015082P07AtanValue.lo = q11EdgeS003G015082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G015082P07.a.hi = N3.frac (744034687803) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (744034687803 : Int) * 549755813888 = (744034687803 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G015082P07AtanValue.hi = q11EdgeS003G015082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G015082P07_exact : edge (q11EdgeS003G015082X - pinnedEdge 7) q11EdgeS003G015082Y = q11EdgeS003G015082P07 := by
  rw [q11EdgeS003G015082P07U_exact]
  exact q11EdgeS003G015082P07AtU_exact

end Li2Lean.P0.Q11Data
end
