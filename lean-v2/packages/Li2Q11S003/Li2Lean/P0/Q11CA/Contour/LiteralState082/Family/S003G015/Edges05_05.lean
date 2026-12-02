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
def q11EdgeS003G015082P05U : Rat := ((3790489008578717241253 : Rat) / 2537076659599378422500)
def q11EdgeS003G015082P05LogArgument : Rat := ((14853891200668817711334699939371483005010009 : Rat) / 6436757976683940292625235348358588506250000)
def q11EdgeS003G015082P05AtanArgument : Rat := ((3790489008578717241253 : Rat) / 697197444425000000000)
theorem q11EdgeS003G015082P05U_exact : q11EdgeS003G015082X - pinnedEdge 5 = q11EdgeS003G015082P05U := by
  have hBridge1 : q11EdgeS003G015082X = N3.frac (12020862171456346721881) (5074153319198756845000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2537076659599378422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12020862171456346721881 : Int) * 32 - (28 : Int) * 5074153319198756845000) * (2537076659599378422500 : Int) = (3790489008578717241253 : Int) * 5074153319198756845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G015082X - pinnedEdge 5) = N3.frac (3790489008578717241253) (2537076659599378422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G015082P05U = N3.frac (3790489008578717241253) (2537076659599378422500) := rfl
  have hInt9 : (2537076659599378422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2537076659599378422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3790489008578717241253 : Int) * 2537076659599378422500 = (3790489008578717241253 : Int) * 2537076659599378422500 := rfl
  have hBridge12 : (q11EdgeS003G015082X - pinnedEdge 5) = q11EdgeS003G015082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G015082P05LogArgument_exact : q11EdgeS003G015082P05U ^ 2 + q11EdgeS003G015082Y ^ 2 = q11EdgeS003G015082P05LogArgument := by
  have hBridge1 : q11EdgeS003G015082P05U = N3.frac (3790489008578717241253) (2537076659599378422500) := rfl
  have hInt2 : (2537076659599378422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2537076659599378422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6436757976683940292625235348358588506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3790489008578717241253 : Int) * (3790489008578717241253 : Int) * (6436757976683940292625235348358588506250000 : Int) = (14367806924156066747754074939371483005010009 : Int) * 2537076659599378422500 * 2537076659599378422500 := rfl
  have hBridge6 : (q11EdgeS003G015082P05U * q11EdgeS003G015082P05U) = N3.frac (14367806924156066747754074939371483005010009) (6436757976683940292625235348358588506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P05U ^ 2) = (q11EdgeS003G015082P05U * q11EdgeS003G015082P05U) := pow_two q11EdgeS003G015082P05U
  have hBridge8 : (q11EdgeS003G015082P05U ^ 2) = N3.frac (14367806924156066747754074939371483005010009) (6436757976683940292625235348358588506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082Y = N3.frac (278878977770000000) (1014830663839751369) := rfl
  have hInt10 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1029881276269430446820037655737374161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (278878977770000000 : Int) * (278878977770000000 : Int) * (1029881276269430446820037655737374161 : Int) = (77773484242040154172900000000000000 : Int) * 1014830663839751369 * 1014830663839751369 := rfl
  have hBridge14 : (q11EdgeS003G015082Y * q11EdgeS003G015082Y) = N3.frac (77773484242040154172900000000000000) (1029881276269430446820037655737374161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G015082Y ^ 2) = (q11EdgeS003G015082Y * q11EdgeS003G015082Y) := pow_two q11EdgeS003G015082Y
  have hBridge16 : (q11EdgeS003G015082Y ^ 2) = N3.frac (77773484242040154172900000000000000) (1029881276269430446820037655737374161) := hBridge15.trans hBridge14
  have hInt17 : (6436757976683940292625235348358588506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1029881276269430446820037655737374161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6436757976683940292625235348358588506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14367806924156066747754074939371483005010009 : Int) * 1029881276269430446820037655737374161 + (77773484242040154172900000000000000 : Int) * 6436757976683940292625235348358588506250000) * (6436757976683940292625235348358588506250000 : Int) = (14853891200668817711334699939371483005010009 : Int) * 6436757976683940292625235348358588506250000 * 1029881276269430446820037655737374161 := rfl
  have hBridge21 : ((q11EdgeS003G015082P05U ^ 2) + (q11EdgeS003G015082Y ^ 2)) = N3.frac (14853891200668817711334699939371483005010009) (6436757976683940292625235348358588506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G015082P05LogArgument = N3.frac (14853891200668817711334699939371483005010009) (6436757976683940292625235348358588506250000) := rfl
  have hInt23 : (6436757976683940292625235348358588506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6436757976683940292625235348358588506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14853891200668817711334699939371483005010009 : Int) * 6436757976683940292625235348358588506250000 = (14853891200668817711334699939371483005010009 : Int) * 6436757976683940292625235348358588506250000 := rfl
  have hBridge26 : ((q11EdgeS003G015082P05U ^ 2) + (q11EdgeS003G015082Y ^ 2)) = q11EdgeS003G015082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G015082P05AtanArgument_exact : q11EdgeS003G015082P05U / q11EdgeS003G015082Y = q11EdgeS003G015082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G015082P05U = N3.frac (3790489008578717241253) (2537076659599378422500) := rfl
  have hBridge2 : q11EdgeS003G015082Y = N3.frac (278878977770000000) (1014830663839751369) := rfl
  have hInt3 : (2537076659599378422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (697197444425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (278878977770000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3790489008578717241253 : Int) * 1014830663839751369 * (697197444425000000000 : Int) = (3790489008578717241253 : Int) * 2537076659599378422500 * (278878977770000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G015082P05U / q11EdgeS003G015082Y) = N3.frac (3790489008578717241253) (697197444425000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G015082P05AtanArgument = N3.frac (3790489008578717241253) (697197444425000000000) := rfl
  have hInt10 : (697197444425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (697197444425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3790489008578717241253 : Int) * 697197444425000000000 = (3790489008578717241253 : Int) * 697197444425000000000 := rfl
  have hBridge13 : (q11EdgeS003G015082P05U / q11EdgeS003G015082Y) = q11EdgeS003G015082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G015082P05LogK : Int := 1
def q11EdgeS003G015082P05LogDown : Rat := ((317163278315 : Rat) / 274877906944)
def q11EdgeS003G015082P05LogUp : Rat := ((1268653113261 : Rat) / 1099511627776)
def q11EdgeS003G015082P05LogY : Rat := ((42285371371 : Rat) / 592041185259)
theorem q11EdgeS003G015082P05LogK_exact : logRed q11EdgeS003G015082P05LogArgument = q11EdgeS003G015082P05LogK := by
  have hBridge1 : q11EdgeS003G015082P05LogArgument = N3.frac (14853891200668817711334699939371483005010009) (6436757976683940292625235348358588506250000) := rfl
  have hInt2 : (6436757976683940292625235348358588506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (15142841138459524189204388725404003178889 : Int) * 14853891200668817711334699939371483005010009 + (-34944628266972402471598921277330964529962 : Int) * 6436757976683940292625235348358588506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G015082P05LogArgument.num = (14853891200668817711334699939371483005010009 : Int) ∧ q11EdgeS003G015082P05LogArgument.den = (6436757976683940292625235348358588506250000 : Nat) := N3.canonical hInt2 (15142841138459524189204388725404003178889) (-34944628266972402471598921277330964529962) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14853891200668817711334699939371483005010009 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14853891200668817711334699939371483005010009 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14853891200668817711334699939371483005010009 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6436757976683940292625235348358588506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6436757976683940292625235348358588506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6436757976683940292625235348358588506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6436757976683940292625235348358588506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12873515953367880585250470696717177012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14853891200668817711334699939371483005010009 : Int) * 1 * (12873515953367880585250470696717177012500000 : Int) = (14853891200668817711334699939371483005010009 : Int) * 6436757976683940292625235348358588506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G015082P05LogArgument / pow2z (1 : Int)) = N3.frac (14853891200668817711334699939371483005010009) (12873515953367880585250470696717177012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12873515953367880585250470696717177012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12873515953367880585250470696717177012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14853891200668817711334699939371483005010009 : Int) * 3 ≤ (4 : Int) * 12873515953367880585250470696717177012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6932390211465069206997782968754259034969973 rfl
  have hBridge42 : (q11EdgeS003G015082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12873515953367880585250470696717177012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12873515953367880585250470696717177012499999 rfl
  have hInt45 : (2 : Int) * 12873515953367880585250470696717177012500000 ≤ (14853891200668817711334699939371483005010009 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18814641695270691963503158424680094990030027 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G015082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G015082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G015082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14853891200668817711334699939371483005010009 : Int) - (Nat.log2 6436757976683940292625235348358588506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G015082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G015082P05LogDown_exact : rdn (q11EdgeS003G015082P05LogArgument / pow2z q11EdgeS003G015082P05LogK) = q11EdgeS003G015082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G015082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G015082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G015082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P05LogArgument = N3.frac (14853891200668817711334699939371483005010009) (6436757976683940292625235348358588506250000) := rfl
  have hInt10 : (6436757976683940292625235348358588506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12873515953367880585250470696717177012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14853891200668817711334699939371483005010009 : Int) * 1 * (12873515953367880585250470696717177012500000 : Int) = (14853891200668817711334699939371483005010009 : Int) * 6436757976683940292625235348358588506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P05LogArgument / pow2z q11EdgeS003G015082P05LogK) = N3.frac (14853891200668817711334699939371483005010009) (12873515953367880585250470696717177012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12873515953367880585250470696717177012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1268653113260 : Int) * 12873515953367880585250470696717177012500000 ≤ (14853891200668817711334699939371483005010009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12536135109114329620219910567044023012409984 rfl
  have hInt18 : (14853891200668817711334699939371483005010009 : Int) * 1099511627776 < ((1268653113260 : Int)+1) * 12873515953367880585250470696717177012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337380844253550965030560129673154000090015 rfl
  have hBridge19 : (rdn (q11EdgeS003G015082P05LogArgument / pow2z q11EdgeS003G015082P05LogK)) = N3.frac (1268653113260) 1099511627776 := root129_rdn_cert (1268653113260 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G015082P05LogDown = N3.frac (317163278315) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1268653113260 : Int) * 274877906944 = (317163278315 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G015082P05LogArgument / pow2z q11EdgeS003G015082P05LogK)) = q11EdgeS003G015082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G015082P05LogUp_exact : rup (q11EdgeS003G015082P05LogArgument / pow2z q11EdgeS003G015082P05LogK) = q11EdgeS003G015082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G015082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G015082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G015082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P05LogArgument = N3.frac (14853891200668817711334699939371483005010009) (6436757976683940292625235348358588506250000) := rfl
  have hInt10 : (6436757976683940292625235348358588506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12873515953367880585250470696717177012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14853891200668817711334699939371483005010009 : Int) * 1 * (12873515953367880585250470696717177012500000 : Int) = (14853891200668817711334699939371483005010009 : Int) * 6436757976683940292625235348358588506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P05LogArgument / pow2z q11EdgeS003G015082P05LogK) = N3.frac (14853891200668817711334699939371483005010009) (12873515953367880585250470696717177012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12873515953367880585250470696717177012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1268653113261 : Int)-1) * 12873515953367880585250470696717177012500000 < (14853891200668817711334699939371483005010009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12536135109114329620219910567044023012409983 rfl
  have hInt18 : (14853891200668817711334699939371483005010009 : Int) * 1099511627776 ≤ (1268653113261 : Int) * 12873515953367880585250470696717177012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 337380844253550965030560129673154000090016 rfl
  have hBridge19 : (rup (q11EdgeS003G015082P05LogArgument / pow2z q11EdgeS003G015082P05LogK)) = N3.frac (1268653113261) 1099511627776 := root129_rup_cert (1268653113261 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G015082P05LogUp = N3.frac (1268653113261) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1268653113261 : Int) * 1099511627776 = (1268653113261 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G015082P05LogArgument / pow2z q11EdgeS003G015082P05LogK)) = q11EdgeS003G015082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G015082P05LogY_exact : logCoordinate q11EdgeS003G015082P05LogDown = q11EdgeS003G015082P05LogY := by
  have hBridge1 : q11EdgeS003G015082P05LogDown = N3.frac (317163278315) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((317163278315 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (42285371371 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G015082P05LogDown - (1 : Rat)) = N3.frac (42285371371) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((317163278315 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (592041185259 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G015082P05LogDown + (1 : Rat)) = N3.frac (592041185259) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42285371371 : Int) * 274877906944 * (592041185259 : Int) = (42285371371 : Int) * 274877906944 * (592041185259 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G015082P05LogDown - (1 : Rat)) / (q11EdgeS003G015082P05LogDown + (1 : Rat))) = N3.frac (42285371371) (592041185259) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G015082P05LogDown = ((q11EdgeS003G015082P05LogDown - (1 : Rat)) / (q11EdgeS003G015082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G015082P05LogDown = N3.frac (42285371371) (592041185259) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G015082P05LogY = N3.frac (42285371371) (592041185259) := rfl
  have hInt23 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42285371371 : Int) * 592041185259 = (42285371371 : Int) * 592041185259 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G015082P05LogDown = q11EdgeS003G015082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G015082P05LogH0 : Rat := ((680140737104224235840280552623542535924017660986529260085042739913647855188263415544397826109477336962606885434617405284 : Rat) / 678982637381116913282382077197167021079484535531489265033129867185298228813879857647271874031169618143098381756510239795)
def q11EdgeS003G015082P05LogH1 : Rat := ((647687714775323777938675543187557860457823437584175771691384447658362903968865351950905784559929 : Rat) / 1937112439537117891030595986504809845387494622907137379080017993747396741489502115790762617189195)
def q11EdgeS003G015082P05LogH2 : Rat := ((1109345568173173213889093848536977192044008165578960412746441634092886304 : Rat) / 5526510394850049213010839215375663111406832727585454926960537937171746595)
def q11EdgeS003G015082P05LogH3 : Rat := ((452278543800822650122799942701595167918120633517 : Rat) / 3153386093755494842242208790331928217841524894399)
def q11EdgeS003G015082P05LogH4 : Rat := ((143397514413316578727580 : Rat) / 1285213471823899049289297)
def q11EdgeS003G015082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G015082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G015082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G015082P05LogP1 : Rat := ((1788052631983386419641 : Rat) / 350512765042881558897081)
def q11EdgeS003G015082P05LogP2 : Rat := ((3197132214742715511824569101276344950568881 : Rat) / 122859198458006292554891251571373826669150320561)
def q11EdgeS003G015082P05LogP3 : Rat := ((5716640671369585860777172155137469854729994603042712012741791721 : Rat) / 43063717362467915945539006873057115153819475799367181249043152757182441)
def q11EdgeS003G015082P05LogP4 : Rat := ((10221654398545661173935281912224093559778470929192819601215691821196879283325525592161 : Rat) / 15094382645743775774264384310427089704318139918756914642181958392836857725892224278889059354721)
def q11EdgeS003G015082P05LogP5 : Rat := ((18276856050544128157483026466170323381062090119107392726434617853141366162573246334313283669570722166034201 : Rat) / 5290773797774936986615964237900002761658321056089526740517895068976349834913349540108612005437685336179987390310469401)
def q11EdgeS003G015082P05LogP6 : Rat := ((32679980565556909367427245729341566814424964730418875442196783877812015607802212853524264691739932161792618504327960261344141841 : Rat) / 1854483753074520639099948498787103702580364679751443953340897538040683905591528855161448103870501413185248103422052664974950064713312958718481)
theorem q11EdgeS003G015082P05LogH6_exact : hsum (q11EdgeS003G015082P05LogY ^ 2) 6 0 = q11EdgeS003G015082P05LogH6 := by
  have hBridge1 : q11EdgeS003G015082P05LogY = N3.frac (42285371371) (592041185259) := rfl
  have hInt2 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42285371371 : Int) * (42285371371 : Int) * (350512765042881558897081 : Int) = (1788052631983386419641 : Int) * 592041185259 * 592041185259 := rfl
  have hBridge6 : (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogY) = N3.frac (1788052631983386419641) (350512765042881558897081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P05LogY ^ 2) = (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogY) := pow_two q11EdgeS003G015082P05LogY
  have hBridge8 : (q11EdgeS003G015082P05LogY ^ 2) = N3.frac (1788052631983386419641) (350512765042881558897081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G015082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G015082P05LogH5_exact : hsum (q11EdgeS003G015082P05LogY ^ 2) 5 1 = q11EdgeS003G015082P05LogH5 := by
  have hBridge1 : q11EdgeS003G015082P05LogY = N3.frac (42285371371) (592041185259) := rfl
  have hInt2 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42285371371 : Int) * (42285371371 : Int) * (350512765042881558897081 : Int) = (1788052631983386419641 : Int) * 592041185259 * 592041185259 := rfl
  have hBridge6 : (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogY) = N3.frac (1788052631983386419641) (350512765042881558897081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P05LogY ^ 2) = (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogY) := pow_two q11EdgeS003G015082P05LogY
  have hBridge8 : (q11EdgeS003G015082P05LogY ^ 2) = N3.frac (1788052631983386419641) (350512765042881558897081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1788052631983386419641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 350512765042881558897081 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G015082P05LogY ^ 2) * q11EdgeS003G015082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G015082P05LogY ^ 2) * q11EdgeS003G015082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G015082P05LogY ^ 2) * q11EdgeS003G015082P05LogH6)) = q11EdgeS003G015082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P05LogY ^ 2) 5 0 q11EdgeS003G015082P05LogH6 q11EdgeS003G015082P05LogH5 q11EdgeS003G015082P05LogH6_exact hBridge32
theorem q11EdgeS003G015082P05LogH4_exact : hsum (q11EdgeS003G015082P05LogY ^ 2) 4 2 = q11EdgeS003G015082P05LogH4 := by
  have hBridge1 : q11EdgeS003G015082P05LogY = N3.frac (42285371371) (592041185259) := rfl
  have hInt2 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42285371371 : Int) * (42285371371 : Int) * (350512765042881558897081 : Int) = (1788052631983386419641 : Int) * 592041185259 * 592041185259 := rfl
  have hBridge6 : (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogY) = N3.frac (1788052631983386419641) (350512765042881558897081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P05LogY ^ 2) = (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogY) := pow_two q11EdgeS003G015082P05LogY
  have hBridge8 : (q11EdgeS003G015082P05LogY ^ 2) = N3.frac (1788052631983386419641) (350512765042881558897081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P05LogH4 = N3.frac (143397514413316578727580) (1285213471823899049289297) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3855640415471697147867891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1788052631983386419641 : Int) * (1 : Int) * (3855640415471697147867891 : Int) = (1788052631983386419641 : Int) * 350512765042881558897081 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G015082P05LogY ^ 2) * q11EdgeS003G015082P05LogH5) = N3.frac (1788052631983386419641) (3855640415471697147867891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3855640415471697147867891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1285213471823899049289297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3855640415471697147867891 + (1788052631983386419641 : Int) * 9) * (1285213471823899049289297 : Int) = (143397514413316578727580 : Int) * 9 * 3855640415471697147867891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G015082P05LogY ^ 2) * q11EdgeS003G015082P05LogH5)) = N3.frac (143397514413316578727580) (1285213471823899049289297) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1285213471823899049289297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1285213471823899049289297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (143397514413316578727580 : Int) * 1285213471823899049289297 = (143397514413316578727580 : Int) * 1285213471823899049289297 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G015082P05LogY ^ 2) * q11EdgeS003G015082P05LogH5)) = q11EdgeS003G015082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P05LogY ^ 2) 4 1 q11EdgeS003G015082P05LogH5 q11EdgeS003G015082P05LogH4 q11EdgeS003G015082P05LogH5_exact hBridge32
theorem q11EdgeS003G015082P05LogH3_exact : hsum (q11EdgeS003G015082P05LogY ^ 2) 3 3 = q11EdgeS003G015082P05LogH3 := by
  have hBridge1 : q11EdgeS003G015082P05LogY = N3.frac (42285371371) (592041185259) := rfl
  have hInt2 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42285371371 : Int) * (42285371371 : Int) * (350512765042881558897081 : Int) = (1788052631983386419641 : Int) * 592041185259 * 592041185259 := rfl
  have hBridge6 : (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogY) = N3.frac (1788052631983386419641) (350512765042881558897081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P05LogY ^ 2) = (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogY) := pow_two q11EdgeS003G015082P05LogY
  have hBridge8 : (q11EdgeS003G015082P05LogY ^ 2) = N3.frac (1788052631983386419641) (350512765042881558897081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P05LogH3 = N3.frac (452278543800822650122799942701595167918120633517) (3153386093755494842242208790331928217841524894399) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P05LogH4 = N3.frac (143397514413316578727580) (1285213471823899049289297) := rfl
  have hInt19 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1285213471823899049289297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (450483727679356406034601255761704031120217842057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1788052631983386419641 : Int) * (143397514413316578727580 : Int) * (450483727679356406034601255761704031120217842057 : Int) = (256402303066606298314098134270162399700398780 : Int) * 350512765042881558897081 * 1285213471823899049289297 := rfl
  have hBridge23 : ((q11EdgeS003G015082P05LogY ^ 2) * q11EdgeS003G015082P05LogH4) = N3.frac (256402303066606298314098134270162399700398780) (450483727679356406034601255761704031120217842057) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (450483727679356406034601255761704031120217842057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3153386093755494842242208790331928217841524894399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 450483727679356406034601255761704031120217842057 + (256402303066606298314098134270162399700398780 : Int) * 7) * (3153386093755494842242208790331928217841524894399 : Int) = (452278543800822650122799942701595167918120633517 : Int) * 7 * 450483727679356406034601255761704031120217842057 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G015082P05LogY ^ 2) * q11EdgeS003G015082P05LogH4)) = N3.frac (452278543800822650122799942701595167918120633517) (3153386093755494842242208790331928217841524894399) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3153386093755494842242208790331928217841524894399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3153386093755494842242208790331928217841524894399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (452278543800822650122799942701595167918120633517 : Int) * 3153386093755494842242208790331928217841524894399 = (452278543800822650122799942701595167918120633517 : Int) * 3153386093755494842242208790331928217841524894399 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G015082P05LogY ^ 2) * q11EdgeS003G015082P05LogH4)) = q11EdgeS003G015082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P05LogY ^ 2) 3 2 q11EdgeS003G015082P05LogH4 q11EdgeS003G015082P05LogH3 q11EdgeS003G015082P05LogH4_exact hBridge32
theorem q11EdgeS003G015082P05LogH2_exact : hsum (q11EdgeS003G015082P05LogY ^ 2) 2 4 = q11EdgeS003G015082P05LogH2 := by
  have hBridge1 : q11EdgeS003G015082P05LogY = N3.frac (42285371371) (592041185259) := rfl
  have hInt2 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42285371371 : Int) * (42285371371 : Int) * (350512765042881558897081 : Int) = (1788052631983386419641 : Int) * 592041185259 * 592041185259 := rfl
  have hBridge6 : (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogY) = N3.frac (1788052631983386419641) (350512765042881558897081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P05LogY ^ 2) = (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogY) := pow_two q11EdgeS003G015082P05LogY
  have hBridge8 : (q11EdgeS003G015082P05LogY ^ 2) = N3.frac (1788052631983386419641) (350512765042881558897081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P05LogH2 = N3.frac (1109345568173173213889093848536977192044008165578960412746441634092886304) (5526510394850049213010839215375663111406832727585454926960537937171746595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P05LogH3 = N3.frac (452278543800822650122799942701595167918120633517) (3153386093755494842242208790331928217841524894399) := rfl
  have hInt19 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3153386093755494842242208790331928217841524894399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1105302078970009842602167843075132622281366545517090985392107587434349319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1788052631983386419641 : Int) * (452278543800822650122799942701595167918120633517 : Int) * (1105302078970009842602167843075132622281366545517090985392107587434349319 : Int) = (808697840632674257385201092368913952528324012373885470866809331707397 : Int) * 350512765042881558897081 * 3153386093755494842242208790331928217841524894399 := rfl
  have hBridge23 : ((q11EdgeS003G015082P05LogY ^ 2) * q11EdgeS003G015082P05LogH3) = N3.frac (808697840632674257385201092368913952528324012373885470866809331707397) (1105302078970009842602167843075132622281366545517090985392107587434349319) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1105302078970009842602167843075132622281366545517090985392107587434349319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5526510394850049213010839215375663111406832727585454926960537937171746595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1105302078970009842602167843075132622281366545517090985392107587434349319 + (808697840632674257385201092368913952528324012373885470866809331707397 : Int) * 5) * (5526510394850049213010839215375663111406832727585454926960537937171746595 : Int) = (1109345568173173213889093848536977192044008165578960412746441634092886304 : Int) * 5 * 1105302078970009842602167843075132622281366545517090985392107587434349319 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G015082P05LogY ^ 2) * q11EdgeS003G015082P05LogH3)) = N3.frac (1109345568173173213889093848536977192044008165578960412746441634092886304) (5526510394850049213010839215375663111406832727585454926960537937171746595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5526510394850049213010839215375663111406832727585454926960537937171746595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5526510394850049213010839215375663111406832727585454926960537937171746595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1109345568173173213889093848536977192044008165578960412746441634092886304 : Int) * 5526510394850049213010839215375663111406832727585454926960537937171746595 = (1109345568173173213889093848536977192044008165578960412746441634092886304 : Int) * 5526510394850049213010839215375663111406832727585454926960537937171746595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G015082P05LogY ^ 2) * q11EdgeS003G015082P05LogH3)) = q11EdgeS003G015082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P05LogY ^ 2) 2 3 q11EdgeS003G015082P05LogH3 q11EdgeS003G015082P05LogH2 q11EdgeS003G015082P05LogH3_exact hBridge32
theorem q11EdgeS003G015082P05LogH1_exact : hsum (q11EdgeS003G015082P05LogY ^ 2) 1 5 = q11EdgeS003G015082P05LogH1 := by
  have hBridge1 : q11EdgeS003G015082P05LogY = N3.frac (42285371371) (592041185259) := rfl
  have hInt2 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42285371371 : Int) * (42285371371 : Int) * (350512765042881558897081 : Int) = (1788052631983386419641 : Int) * 592041185259 * 592041185259 := rfl
  have hBridge6 : (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogY) = N3.frac (1788052631983386419641) (350512765042881558897081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P05LogY ^ 2) = (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogY) := pow_two q11EdgeS003G015082P05LogY
  have hBridge8 : (q11EdgeS003G015082P05LogY ^ 2) = N3.frac (1788052631983386419641) (350512765042881558897081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P05LogH1 = N3.frac (647687714775323777938675543187557860457823437584175771691384447658362903968865351950905784559929) (1937112439537117891030595986504809845387494622907137379080017993747396741489502115790762617189195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P05LogH2 = N3.frac (1109345568173173213889093848536977192044008165578960412746441634092886304) (5526510394850049213010839215375663111406832727585454926960537937171746595) := rfl
  have hInt19 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5526510394850049213010839215375663111406832727585454926960537937171746595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1937112439537117891030595986504809845387494622907137379080017993747396741489502115790762617189195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1788052631983386419641 : Int) * (1109345568173173213889093848536977192044008165578960412746441634092886304 : Int) * (1937112439537117891030595986504809845387494622907137379080017993747396741489502115790762617189195 : Int) = (1983568262951147595143547685954578661991896615129978664711783075897323472364646687318245496864 : Int) * 350512765042881558897081 * 5526510394850049213010839215375663111406832727585454926960537937171746595 := rfl
  have hBridge23 : ((q11EdgeS003G015082P05LogY ^ 2) * q11EdgeS003G015082P05LogH2) = N3.frac (1983568262951147595143547685954578661991896615129978664711783075897323472364646687318245496864) (1937112439537117891030595986504809845387494622907137379080017993747396741489502115790762617189195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1937112439537117891030595986504809845387494622907137379080017993747396741489502115790762617189195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1937112439537117891030595986504809845387494622907137379080017993747396741489502115790762617189195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1937112439537117891030595986504809845387494622907137379080017993747396741489502115790762617189195 + (1983568262951147595143547685954578661991896615129978664711783075897323472364646687318245496864 : Int) * 3) * (1937112439537117891030595986504809845387494622907137379080017993747396741489502115790762617189195 : Int) = (647687714775323777938675543187557860457823437584175771691384447658362903968865351950905784559929 : Int) * 3 * 1937112439537117891030595986504809845387494622907137379080017993747396741489502115790762617189195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G015082P05LogY ^ 2) * q11EdgeS003G015082P05LogH2)) = N3.frac (647687714775323777938675543187557860457823437584175771691384447658362903968865351950905784559929) (1937112439537117891030595986504809845387494622907137379080017993747396741489502115790762617189195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1937112439537117891030595986504809845387494622907137379080017993747396741489502115790762617189195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1937112439537117891030595986504809845387494622907137379080017993747396741489502115790762617189195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (647687714775323777938675543187557860457823437584175771691384447658362903968865351950905784559929 : Int) * 1937112439537117891030595986504809845387494622907137379080017993747396741489502115790762617189195 = (647687714775323777938675543187557860457823437584175771691384447658362903968865351950905784559929 : Int) * 1937112439537117891030595986504809845387494622907137379080017993747396741489502115790762617189195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G015082P05LogY ^ 2) * q11EdgeS003G015082P05LogH2)) = q11EdgeS003G015082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P05LogY ^ 2) 1 4 q11EdgeS003G015082P05LogH2 q11EdgeS003G015082P05LogH1 q11EdgeS003G015082P05LogH2_exact hBridge32
theorem q11EdgeS003G015082P05LogH0_exact : hsum (q11EdgeS003G015082P05LogY ^ 2) 0 6 = q11EdgeS003G015082P05LogH0 := by
  have hBridge1 : q11EdgeS003G015082P05LogY = N3.frac (42285371371) (592041185259) := rfl
  have hInt2 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42285371371 : Int) * (42285371371 : Int) * (350512765042881558897081 : Int) = (1788052631983386419641 : Int) * 592041185259 * 592041185259 := rfl
  have hBridge6 : (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogY) = N3.frac (1788052631983386419641) (350512765042881558897081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P05LogY ^ 2) = (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogY) := pow_two q11EdgeS003G015082P05LogY
  have hBridge8 : (q11EdgeS003G015082P05LogY ^ 2) = N3.frac (1788052631983386419641) (350512765042881558897081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P05LogH0 = N3.frac (680140737104224235840280552623542535924017660986529260085042739913647855188263415544397826109477336962606885434617405284) (678982637381116913282382077197167021079484535531489265033129867185298228813879857647271874031169618143098381756510239795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P05LogH1 = N3.frac (647687714775323777938675543187557860457823437584175771691384447658362903968865351950905784559929) (1937112439537117891030595986504809845387494622907137379080017993747396741489502115790762617189195) := rfl
  have hInt19 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1937112439537117891030595986504809845387494622907137379080017993747396741489502115790762617189195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (678982637381116913282382077197167021079484535531489265033129867185298228813879857647271874031169618143098381756510239795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1788052631983386419641 : Int) * (647687714775323777938675543187557860457823437584175771691384447658362903968865351950905784559929 : Int) * (678982637381116913282382077197167021079484535531489265033129867185298228813879857647271874031169618143098381756510239795 : Int) = (1158099723107322557898475426375514844533125455039995051912872728349626374383557897125952078307718819508503678107165489 : Int) * 350512765042881558897081 * 1937112439537117891030595986504809845387494622907137379080017993747396741489502115790762617189195 := rfl
  have hBridge23 : ((q11EdgeS003G015082P05LogY ^ 2) * q11EdgeS003G015082P05LogH1) = N3.frac (1158099723107322557898475426375514844533125455039995051912872728349626374383557897125952078307718819508503678107165489) (678982637381116913282382077197167021079484535531489265033129867185298228813879857647271874031169618143098381756510239795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (678982637381116913282382077197167021079484535531489265033129867185298228813879857647271874031169618143098381756510239795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (678982637381116913282382077197167021079484535531489265033129867185298228813879857647271874031169618143098381756510239795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 678982637381116913282382077197167021079484535531489265033129867185298228813879857647271874031169618143098381756510239795 + (1158099723107322557898475426375514844533125455039995051912872728349626374383557897125952078307718819508503678107165489 : Int) * 1) * (678982637381116913282382077197167021079484535531489265033129867185298228813879857647271874031169618143098381756510239795 : Int) = (680140737104224235840280552623542535924017660986529260085042739913647855188263415544397826109477336962606885434617405284 : Int) * 1 * 678982637381116913282382077197167021079484535531489265033129867185298228813879857647271874031169618143098381756510239795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G015082P05LogY ^ 2) * q11EdgeS003G015082P05LogH1)) = N3.frac (680140737104224235840280552623542535924017660986529260085042739913647855188263415544397826109477336962606885434617405284) (678982637381116913282382077197167021079484535531489265033129867185298228813879857647271874031169618143098381756510239795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (678982637381116913282382077197167021079484535531489265033129867185298228813879857647271874031169618143098381756510239795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (678982637381116913282382077197167021079484535531489265033129867185298228813879857647271874031169618143098381756510239795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (680140737104224235840280552623542535924017660986529260085042739913647855188263415544397826109477336962606885434617405284 : Int) * 678982637381116913282382077197167021079484535531489265033129867185298228813879857647271874031169618143098381756510239795 = (680140737104224235840280552623542535924017660986529260085042739913647855188263415544397826109477336962606885434617405284 : Int) * 678982637381116913282382077197167021079484535531489265033129867185298228813879857647271874031169618143098381756510239795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G015082P05LogY ^ 2) * q11EdgeS003G015082P05LogH1)) = q11EdgeS003G015082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P05LogY ^ 2) 0 5 q11EdgeS003G015082P05LogH1 q11EdgeS003G015082P05LogH0 q11EdgeS003G015082P05LogH1_exact hBridge32
theorem q11EdgeS003G015082P05LogP0_exact : (q11EdgeS003G015082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G015082P05LogP0 := by
  have hBridge1 : q11EdgeS003G015082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G015082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G015082P05LogP1_exact : (q11EdgeS003G015082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G015082P05LogP1 := by
  have hBridge1 : q11EdgeS003G015082P05LogP1 = N3.frac (1788052631983386419641) (350512765042881558897081) := rfl
  have hBridge2 : q11EdgeS003G015082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G015082P05LogY = N3.frac (42285371371) (592041185259) := rfl
  have hInt4 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42285371371 : Int) * (42285371371 : Int) * (350512765042881558897081 : Int) = (1788052631983386419641 : Int) * 592041185259 * 592041185259 := rfl
  have hBridge8 : (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogY) = N3.frac (1788052631983386419641) (350512765042881558897081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P05LogY ^ 2) = (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogY) := pow_two q11EdgeS003G015082P05LogY
  have hBridge10 : (q11EdgeS003G015082P05LogY ^ 2) = N3.frac (1788052631983386419641) (350512765042881558897081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1788052631983386419641 : Int) * (350512765042881558897081 : Int) = (1788052631983386419641 : Int) * 1 * 350512765042881558897081 := rfl
  have hBridge15 : (q11EdgeS003G015082P05LogP0 * (q11EdgeS003G015082P05LogY ^ 2)) = N3.frac (1788052631983386419641) (350512765042881558897081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1788052631983386419641 : Int) * 350512765042881558897081 = (1788052631983386419641 : Int) * 350512765042881558897081 := rfl
  have hBridge19 : (q11EdgeS003G015082P05LogP0 * (q11EdgeS003G015082P05LogY ^ 2)) = q11EdgeS003G015082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P05LogY ^ 2) 0 q11EdgeS003G015082P05LogP0 q11EdgeS003G015082P05LogP1 q11EdgeS003G015082P05LogP0_exact hBridge19
theorem q11EdgeS003G015082P05LogP2_exact : (q11EdgeS003G015082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G015082P05LogP2 := by
  have hBridge1 : q11EdgeS003G015082P05LogP2 = N3.frac (3197132214742715511824569101276344950568881) (122859198458006292554891251571373826669150320561) := rfl
  have hBridge2 : q11EdgeS003G015082P05LogP1 = N3.frac (1788052631983386419641) (350512765042881558897081) := rfl
  have hBridge3 : q11EdgeS003G015082P05LogY = N3.frac (42285371371) (592041185259) := rfl
  have hInt4 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42285371371 : Int) * (42285371371 : Int) * (350512765042881558897081 : Int) = (1788052631983386419641 : Int) * 592041185259 * 592041185259 := rfl
  have hBridge8 : (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogY) = N3.frac (1788052631983386419641) (350512765042881558897081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P05LogY ^ 2) = (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogY) := pow_two q11EdgeS003G015082P05LogY
  have hBridge10 : (q11EdgeS003G015082P05LogY ^ 2) = N3.frac (1788052631983386419641) (350512765042881558897081) := hBridge9.trans hBridge8
  have hInt11 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (122859198458006292554891251571373826669150320561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1788052631983386419641 : Int) * (1788052631983386419641 : Int) * (122859198458006292554891251571373826669150320561 : Int) = (3197132214742715511824569101276344950568881 : Int) * 350512765042881558897081 * 350512765042881558897081 := rfl
  have hBridge15 : (q11EdgeS003G015082P05LogP1 * (q11EdgeS003G015082P05LogY ^ 2)) = N3.frac (3197132214742715511824569101276344950568881) (122859198458006292554891251571373826669150320561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (122859198458006292554891251571373826669150320561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (122859198458006292554891251571373826669150320561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3197132214742715511824569101276344950568881 : Int) * 122859198458006292554891251571373826669150320561 = (3197132214742715511824569101276344950568881 : Int) * 122859198458006292554891251571373826669150320561 := rfl
  have hBridge19 : (q11EdgeS003G015082P05LogP1 * (q11EdgeS003G015082P05LogY ^ 2)) = q11EdgeS003G015082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P05LogY ^ 2) 1 q11EdgeS003G015082P05LogP1 q11EdgeS003G015082P05LogP2 q11EdgeS003G015082P05LogP1_exact hBridge19
theorem q11EdgeS003G015082P05LogP3_exact : (q11EdgeS003G015082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G015082P05LogP3 := by
  have hBridge1 : q11EdgeS003G015082P05LogP3 = N3.frac (5716640671369585860777172155137469854729994603042712012741791721) (43063717362467915945539006873057115153819475799367181249043152757182441) := rfl
  have hBridge2 : q11EdgeS003G015082P05LogP2 = N3.frac (3197132214742715511824569101276344950568881) (122859198458006292554891251571373826669150320561) := rfl
  have hBridge3 : q11EdgeS003G015082P05LogY = N3.frac (42285371371) (592041185259) := rfl
  have hInt4 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42285371371 : Int) * (42285371371 : Int) * (350512765042881558897081 : Int) = (1788052631983386419641 : Int) * 592041185259 * 592041185259 := rfl
  have hBridge8 : (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogY) = N3.frac (1788052631983386419641) (350512765042881558897081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P05LogY ^ 2) = (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogY) := pow_two q11EdgeS003G015082P05LogY
  have hBridge10 : (q11EdgeS003G015082P05LogY ^ 2) = N3.frac (1788052631983386419641) (350512765042881558897081) := hBridge9.trans hBridge8
  have hInt11 : (122859198458006292554891251571373826669150320561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43063717362467915945539006873057115153819475799367181249043152757182441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3197132214742715511824569101276344950568881 : Int) * (1788052631983386419641 : Int) * (43063717362467915945539006873057115153819475799367181249043152757182441 : Int) = (5716640671369585860777172155137469854729994603042712012741791721 : Int) * 122859198458006292554891251571373826669150320561 * 350512765042881558897081 := rfl
  have hBridge15 : (q11EdgeS003G015082P05LogP2 * (q11EdgeS003G015082P05LogY ^ 2)) = N3.frac (5716640671369585860777172155137469854729994603042712012741791721) (43063717362467915945539006873057115153819475799367181249043152757182441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43063717362467915945539006873057115153819475799367181249043152757182441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43063717362467915945539006873057115153819475799367181249043152757182441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5716640671369585860777172155137469854729994603042712012741791721 : Int) * 43063717362467915945539006873057115153819475799367181249043152757182441 = (5716640671369585860777172155137469854729994603042712012741791721 : Int) * 43063717362467915945539006873057115153819475799367181249043152757182441 := rfl
  have hBridge19 : (q11EdgeS003G015082P05LogP2 * (q11EdgeS003G015082P05LogY ^ 2)) = q11EdgeS003G015082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P05LogY ^ 2) 2 q11EdgeS003G015082P05LogP2 q11EdgeS003G015082P05LogP3 q11EdgeS003G015082P05LogP2_exact hBridge19
theorem q11EdgeS003G015082P05LogP4_exact : (q11EdgeS003G015082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G015082P05LogP4 := by
  have hBridge1 : q11EdgeS003G015082P05LogP4 = N3.frac (10221654398545661173935281912224093559778470929192819601215691821196879283325525592161) (15094382645743775774264384310427089704318139918756914642181958392836857725892224278889059354721) := rfl
  have hBridge2 : q11EdgeS003G015082P05LogP3 = N3.frac (5716640671369585860777172155137469854729994603042712012741791721) (43063717362467915945539006873057115153819475799367181249043152757182441) := rfl
  have hBridge3 : q11EdgeS003G015082P05LogY = N3.frac (42285371371) (592041185259) := rfl
  have hInt4 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42285371371 : Int) * (42285371371 : Int) * (350512765042881558897081 : Int) = (1788052631983386419641 : Int) * 592041185259 * 592041185259 := rfl
  have hBridge8 : (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogY) = N3.frac (1788052631983386419641) (350512765042881558897081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P05LogY ^ 2) = (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogY) := pow_two q11EdgeS003G015082P05LogY
  have hBridge10 : (q11EdgeS003G015082P05LogY ^ 2) = N3.frac (1788052631983386419641) (350512765042881558897081) := hBridge9.trans hBridge8
  have hInt11 : (43063717362467915945539006873057115153819475799367181249043152757182441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15094382645743775774264384310427089704318139918756914642181958392836857725892224278889059354721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5716640671369585860777172155137469854729994603042712012741791721 : Int) * (1788052631983386419641 : Int) * (15094382645743775774264384310427089704318139918756914642181958392836857725892224278889059354721 : Int) = (10221654398545661173935281912224093559778470929192819601215691821196879283325525592161 : Int) * 43063717362467915945539006873057115153819475799367181249043152757182441 * 350512765042881558897081 := rfl
  have hBridge15 : (q11EdgeS003G015082P05LogP3 * (q11EdgeS003G015082P05LogY ^ 2)) = N3.frac (10221654398545661173935281912224093559778470929192819601215691821196879283325525592161) (15094382645743775774264384310427089704318139918756914642181958392836857725892224278889059354721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15094382645743775774264384310427089704318139918756914642181958392836857725892224278889059354721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15094382645743775774264384310427089704318139918756914642181958392836857725892224278889059354721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10221654398545661173935281912224093559778470929192819601215691821196879283325525592161 : Int) * 15094382645743775774264384310427089704318139918756914642181958392836857725892224278889059354721 = (10221654398545661173935281912224093559778470929192819601215691821196879283325525592161 : Int) * 15094382645743775774264384310427089704318139918756914642181958392836857725892224278889059354721 := rfl
  have hBridge19 : (q11EdgeS003G015082P05LogP3 * (q11EdgeS003G015082P05LogY ^ 2)) = q11EdgeS003G015082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P05LogY ^ 2) 3 q11EdgeS003G015082P05LogP3 q11EdgeS003G015082P05LogP4 q11EdgeS003G015082P05LogP3_exact hBridge19
theorem q11EdgeS003G015082P05LogP5_exact : (q11EdgeS003G015082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G015082P05LogP5 := by
  have hBridge1 : q11EdgeS003G015082P05LogP5 = N3.frac (18276856050544128157483026466170323381062090119107392726434617853141366162573246334313283669570722166034201) (5290773797774936986615964237900002761658321056089526740517895068976349834913349540108612005437685336179987390310469401) := rfl
  have hBridge2 : q11EdgeS003G015082P05LogP4 = N3.frac (10221654398545661173935281912224093559778470929192819601215691821196879283325525592161) (15094382645743775774264384310427089704318139918756914642181958392836857725892224278889059354721) := rfl
  have hBridge3 : q11EdgeS003G015082P05LogY = N3.frac (42285371371) (592041185259) := rfl
  have hInt4 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42285371371 : Int) * (42285371371 : Int) * (350512765042881558897081 : Int) = (1788052631983386419641 : Int) * 592041185259 * 592041185259 := rfl
  have hBridge8 : (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogY) = N3.frac (1788052631983386419641) (350512765042881558897081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P05LogY ^ 2) = (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogY) := pow_two q11EdgeS003G015082P05LogY
  have hBridge10 : (q11EdgeS003G015082P05LogY ^ 2) = N3.frac (1788052631983386419641) (350512765042881558897081) := hBridge9.trans hBridge8
  have hInt11 : (15094382645743775774264384310427089704318139918756914642181958392836857725892224278889059354721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5290773797774936986615964237900002761658321056089526740517895068976349834913349540108612005437685336179987390310469401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10221654398545661173935281912224093559778470929192819601215691821196879283325525592161 : Int) * (1788052631983386419641 : Int) * (5290773797774936986615964237900002761658321056089526740517895068976349834913349540108612005437685336179987390310469401 : Int) = (18276856050544128157483026466170323381062090119107392726434617853141366162573246334313283669570722166034201 : Int) * 15094382645743775774264384310427089704318139918756914642181958392836857725892224278889059354721 * 350512765042881558897081 := rfl
  have hBridge15 : (q11EdgeS003G015082P05LogP4 * (q11EdgeS003G015082P05LogY ^ 2)) = N3.frac (18276856050544128157483026466170323381062090119107392726434617853141366162573246334313283669570722166034201) (5290773797774936986615964237900002761658321056089526740517895068976349834913349540108612005437685336179987390310469401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5290773797774936986615964237900002761658321056089526740517895068976349834913349540108612005437685336179987390310469401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5290773797774936986615964237900002761658321056089526740517895068976349834913349540108612005437685336179987390310469401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18276856050544128157483026466170323381062090119107392726434617853141366162573246334313283669570722166034201 : Int) * 5290773797774936986615964237900002761658321056089526740517895068976349834913349540108612005437685336179987390310469401 = (18276856050544128157483026466170323381062090119107392726434617853141366162573246334313283669570722166034201 : Int) * 5290773797774936986615964237900002761658321056089526740517895068976349834913349540108612005437685336179987390310469401 := rfl
  have hBridge19 : (q11EdgeS003G015082P05LogP4 * (q11EdgeS003G015082P05LogY ^ 2)) = q11EdgeS003G015082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P05LogY ^ 2) 4 q11EdgeS003G015082P05LogP4 q11EdgeS003G015082P05LogP5 q11EdgeS003G015082P05LogP4_exact hBridge19
theorem q11EdgeS003G015082P05LogP6_exact : (q11EdgeS003G015082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G015082P05LogP6 := by
  have hBridge1 : q11EdgeS003G015082P05LogP6 = N3.frac (32679980565556909367427245729341566814424964730418875442196783877812015607802212853524264691739932161792618504327960261344141841) (1854483753074520639099948498787103702580364679751443953340897538040683905591528855161448103870501413185248103422052664974950064713312958718481) := rfl
  have hBridge2 : q11EdgeS003G015082P05LogP5 = N3.frac (18276856050544128157483026466170323381062090119107392726434617853141366162573246334313283669570722166034201) (5290773797774936986615964237900002761658321056089526740517895068976349834913349540108612005437685336179987390310469401) := rfl
  have hBridge3 : q11EdgeS003G015082P05LogY = N3.frac (42285371371) (592041185259) := rfl
  have hInt4 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42285371371 : Int) * (42285371371 : Int) * (350512765042881558897081 : Int) = (1788052631983386419641 : Int) * 592041185259 * 592041185259 := rfl
  have hBridge8 : (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogY) = N3.frac (1788052631983386419641) (350512765042881558897081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P05LogY ^ 2) = (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogY) := pow_two q11EdgeS003G015082P05LogY
  have hBridge10 : (q11EdgeS003G015082P05LogY ^ 2) = N3.frac (1788052631983386419641) (350512765042881558897081) := hBridge9.trans hBridge8
  have hInt11 : (5290773797774936986615964237900002761658321056089526740517895068976349834913349540108612005437685336179987390310469401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1854483753074520639099948498787103702580364679751443953340897538040683905591528855161448103870501413185248103422052664974950064713312958718481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18276856050544128157483026466170323381062090119107392726434617853141366162573246334313283669570722166034201 : Int) * (1788052631983386419641 : Int) * (1854483753074520639099948498787103702580364679751443953340897538040683905591528855161448103870501413185248103422052664974950064713312958718481 : Int) = (32679980565556909367427245729341566814424964730418875442196783877812015607802212853524264691739932161792618504327960261344141841 : Int) * 5290773797774936986615964237900002761658321056089526740517895068976349834913349540108612005437685336179987390310469401 * 350512765042881558897081 := rfl
  have hBridge15 : (q11EdgeS003G015082P05LogP5 * (q11EdgeS003G015082P05LogY ^ 2)) = N3.frac (32679980565556909367427245729341566814424964730418875442196783877812015607802212853524264691739932161792618504327960261344141841) (1854483753074520639099948498787103702580364679751443953340897538040683905591528855161448103870501413185248103422052664974950064713312958718481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1854483753074520639099948498787103702580364679751443953340897538040683905591528855161448103870501413185248103422052664974950064713312958718481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1854483753074520639099948498787103702580364679751443953340897538040683905591528855161448103870501413185248103422052664974950064713312958718481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32679980565556909367427245729341566814424964730418875442196783877812015607802212853524264691739932161792618504327960261344141841 : Int) * 1854483753074520639099948498787103702580364679751443953340897538040683905591528855161448103870501413185248103422052664974950064713312958718481 = (32679980565556909367427245729341566814424964730418875442196783877812015607802212853524264691739932161792618504327960261344141841 : Int) * 1854483753074520639099948498787103702580364679751443953340897538040683905591528855161448103870501413185248103422052664974950064713312958718481 := rfl
  have hBridge19 : (q11EdgeS003G015082P05LogP5 * (q11EdgeS003G015082P05LogY ^ 2)) = q11EdgeS003G015082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P05LogY ^ 2) 5 q11EdgeS003G015082P05LogP5 q11EdgeS003G015082P05LogP6 q11EdgeS003G015082P05LogP5_exact hBridge19
def q11EdgeS003G015082P05LogPositive : QI := ⟨((459726081647 : Rat) / 549755813888), ((28732880103 : Rat) / 34359738368)⟩
theorem q11EdgeS003G015082P05LogPositive_exact : logPos q11EdgeS003G015082P05LogArgument q11EdgeS003G015082P05LogK = q11EdgeS003G015082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G015082P05LogArgument q11EdgeS003G015082P05LogK q11EdgeS003G015082P05LogDown q11EdgeS003G015082P05LogUp q11EdgeS003G015082P05LogY q11EdgeS003G015082P05LogH0 q11EdgeS003G015082P05LogP6 q11EdgeS003G015082P05LogPositive
    q11EdgeS003G015082P05LogDown_exact q11EdgeS003G015082P05LogUp_exact q11EdgeS003G015082P05LogY_exact q11EdgeS003G015082P05LogH0_exact q11EdgeS003G015082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P05LogDown = N3.frac (317163278315) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G015082P05LogUp = N3.frac (1268653113261) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G015082P05LogY = N3.frac (42285371371) (592041185259) := rfl
  have hBridge7 : q11EdgeS003G015082P05LogH0 = N3.frac (680140737104224235840280552623542535924017660986529260085042739913647855188263415544397826109477336962606885434617405284) (678982637381116913282382077197167021079484535531489265033129867185298228813879857647271874031169618143098381756510239795) := rfl
  have hBridge8 : q11EdgeS003G015082P05LogP6 = N3.frac (32679980565556909367427245729341566814424964730418875442196783877812015607802212853524264691739932161792618504327960261344141841) (1854483753074520639099948498787103702580364679751443953340897538040683905591528855161448103870501413185248103422052664974950064713312958718481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (317163278315 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317163278314 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G015082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (592041185259 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 592041185258 rfl
  have hInt15 : (0 : Int) * 592041185259 ≤ (42285371371 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42285371371 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G015082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (678982637381116913282382077197167021079484535531489265033129867185298228813879857647271874031169618143098381756510239795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (401985685405398257044953005146709199796884262064824003987648990470857213566362816631917035449227803035510396605769184707802109181905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42285371371 : Int) * (680140737104224235840280552623542535924017660986529260085042739913647855188263415544397826109477336962606885434617405284 : Int) * (401985685405398257044953005146709199796884262064824003987648990470857213566362816631917035449227803035510396605769184707802109181905 : Int) = (28760003652997800945364951408515604489162195433178167991053879299655964027953347646867756215604329296171937290884447721734357724364 : Int) * 592041185259 * 678982637381116913282382077197167021079484535531489265033129867185298228813879857647271874031169618143098381756510239795 := rfl
  have hBridge21 : (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogH0) = N3.frac (28760003652997800945364951408515604489162195433178167991053879299655964027953347646867756215604329296171937290884447721734357724364) (401985685405398257044953005146709199796884262064824003987648990470857213566362816631917035449227803035510396605769184707802109181905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (401985685405398257044953005146709199796884262064824003987648990470857213566362816631917035449227803035510396605769184707802109181905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (401985685405398257044953005146709199796884262064824003987648990470857213566362816631917035449227803035510396605769184707802109181905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (28760003652997800945364951408515604489162195433178167991053879299655964027953347646867756215604329296171937290884447721734357724364 : Int) * (401985685405398257044953005146709199796884262064824003987648990470857213566362816631917035449227803035510396605769184707802109181905 : Int) = (57520007305995601890729902817031208978324390866356335982107758599311928055906695293735512431208658592343874581768895443468715448728 : Int) * 1 * 401985685405398257044953005146709199796884262064824003987648990470857213566362816631917035449227803035510396605769184707802109181905 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogH0)) = N3.frac (57520007305995601890729902817031208978324390866356335982107758599311928055906695293735512431208658592343874581768895443468715448728) (401985685405398257044953005146709199796884262064824003987648990470857213566362816631917035449227803035510396605769184707802109181905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1854483753074520639099948498787103702580364679751443953340897538040683905591528855161448103870501413185248103422052664974950064713312958718481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1097930759213797884525991688187774599979426521700504835652653671300481540029374000919683075218309802108828777683973873690489071857208556116293628948071579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42285371371 : Int) * (32679980565556909367427245729341566814424964730418875442196783877812015607802212853524264691739932161792618504327960261344141841 : Int) * (1097930759213797884525991688187774599979426521700504835652653671300481540029374000919683075218309802108828777683973873690489071857208556116293628948071579 : Int) = (1381885114611636524036649776488881904054969073439339048461482850335106566901964855626863158649925867611747730542034370429867253381984634011 : Int) * 592041185259 * 1854483753074520639099948498787103702580364679751443953340897538040683905591528855161448103870501413185248103422052664974950064713312958718481 := rfl
  have hBridge31 : (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogP6) = N3.frac (1381885114611636524036649776488881904054969073439339048461482850335106566901964855626863158649925867611747730542034370429867253381984634011) (1097930759213797884525991688187774599979426521700504835652653671300481540029374000919683075218309802108828777683973873690489071857208556116293628948071579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (592041185259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (42285371371 : Int) * (42285371371 : Int) * (350512765042881558897081 : Int) = (1788052631983386419641 : Int) * 592041185259 * 592041185259 := rfl
  have hBridge36 : (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogY) = N3.frac (1788052631983386419641) (350512765042881558897081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G015082P05LogY ^ 2) = (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogY) := pow_two q11EdgeS003G015082P05LogY
  have hBridge38 : (q11EdgeS003G015082P05LogY ^ 2) = N3.frac (1788052631983386419641) (350512765042881558897081) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 350512765042881558897081 - (1788052631983386419641 : Int) * 1) * (350512765042881558897081 : Int) = (348724712410898172477440 : Int) * 1 * 350512765042881558897081 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G015082P05LogY ^ 2)) = N3.frac (348724712410898172477440) (350512765042881558897081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1097930759213797884525991688187774599979426521700504835652653671300481540029374000919683075218309802108828777683973873690489071857208556116293628948071579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (350512765042881558897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1092329941841262030611473840246997446216758604482511410781630882437784514961320637314121259347085138678756841400773234877527852596964081172796511575080960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (348724712410898172477440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1381885114611636524036649776488881904054969073439339048461482850335106566901964855626863158649925867611747730542034370429867253381984634011 : Int) * 350512765042881558897081 * (1092329941841262030611473840246997446216758604482511410781630882437784514961320637314121259347085138678756841400773234877527852596964081172796511575080960 : Int) = (1381885114611636524036649776488881904054969073439339048461482850335106566901964855626863158649925867611747730542034370429867253381984634011 : Int) * 1097930759213797884525991688187774599979426521700504835652653671300481540029374000919683075218309802108828777683973873690489071857208556116293628948071579 * (348724712410898172477440 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogP6) / ((1 : Rat) - (q11EdgeS003G015082P05LogY ^ 2))) = N3.frac (1381885114611636524036649776488881904054969073439339048461482850335106566901964855626863158649925867611747730542034370429867253381984634011) (1092329941841262030611473840246997446216758604482511410781630882437784514961320637314121259347085138678756841400773234877527852596964081172796511575080960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1092329941841262030611473840246997446216758604482511410781630882437784514961320637314121259347085138678756841400773234877527852596964081172796511575080960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (546164970920631015305736920123498723108379302241255705390815441218892257480660318657060629673542569339378420700386617438763926298482040586398255787540480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1381885114611636524036649776488881904054969073439339048461482850335106566901964855626863158649925867611747730542034370429867253381984634011 : Int) * (546164970920631015305736920123498723108379302241255705390815441218892257480660318657060629673542569339378420700386617438763926298482040586398255787540480 : Int) = (1381885114611636524036649776488881904054969073439339048461482850335106566901964855626863158649925867611747730542034370429867253381984634011 : Int) * 1 * 1092329941841262030611473840246997446216758604482511410781630882437784514961320637314121259347085138678756841400773234877527852596964081172796511575080960 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogP6) / ((1 : Rat) - (q11EdgeS003G015082P05LogY ^ 2)))) = N3.frac (1381885114611636524036649776488881904054969073439339048461482850335106566901964855626863158649925867611747730542034370429867253381984634011) (546164970920631015305736920123498723108379302241255705390815441218892257480660318657060629673542569339378420700386617438763926298482040586398255787540480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G015082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G015082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G015082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G015082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1268653113261 : Int) * 274877906944 - (317163278315 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS003G015082P05LogUp - q11EdgeS003G015082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1268653113260 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (317163278315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1268653113260 : Int) = (1 : Int) * 1099511627776 * (317163278315 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G015082P05LogUp - q11EdgeS003G015082P05LogDown) / q11EdgeS003G015082P05LogDown) = N3.frac (1) (1268653113260) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (401985685405398257044953005146709199796884262064824003987648990470857213566362816631917035449227803035510396605769184707802109181905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (546164970920631015305736920123498723108379302241255705390815441218892257480660318657060629673542569339378420700386617438763926298482040586398255787540480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (42054702760888588178541742849509401679345206272576689315092788973854703826010844536593668484862777839132138393929769542784822324983117125152665695640616960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((57520007305995601890729902817031208978324390866356335982107758599311928055906695293735512431208658592343874581768895443468715448728 : Int) * 546164970920631015305736920123498723108379302241255705390815441218892257480660318657060629673542569339378420700386617438763926298482040586398255787540480 - (1381885114611636524036649776488881904054969073439339048461482850335106566901964855626863158649925867611747730542034370429867253381984634011 : Int) * 401985685405398257044953005146709199796884262064824003987648990470857213566362816631917035449227803035510396605769184707802109181905) * (42054702760888588178541742849509401679345206272576689315092788973854703826010844536593668484862777839132138393929769542784822324983117125152665695640616960 : Int) = (6017594401696717002506384076419368585750364301459108967185228331316162648690382849835168690660519828545615862652373415461699229463813457402349115900190049 : Int) * 401985685405398257044953005146709199796884262064824003987648990470857213566362816631917035449227803035510396605769184707802109181905 * 546164970920631015305736920123498723108379302241255705390815441218892257480660318657060629673542569339378420700386617438763926298482040586398255787540480 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogP6) / ((1 : Rat) - (q11EdgeS003G015082P05LogY ^ 2))))) = N3.frac (6017594401696717002506384076419368585750364301459108967185228331316162648690382849835168690660519828545615862652373415461699229463813457402349115900190049) (42054702760888588178541742849509401679345206272576689315092788973854703826010844536593668484862777839132138393929769542784822324983117125152665695640616960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G015082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (42054702760888588178541742849509401679345206272576689315092788973854703826010844536593668484862777839132138393929769542784822324983117125152665695640616960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4010648990715845887998747143698635261473198535211247378834990403542967207528194860133520935522344383156980361359574274328691704271613800540224618496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((6017594401696717002506384076419368585750364301459108967185228331316162648690382849835168690660519828545615862652373415461699229463813457402349115900190049 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 42054702760888588178541742849509401679345206272576689315092788973854703826010844536593668484862777839132138393929769542784822324983117125152665695640616960) * (4010648990715845887998747143698635261473198535211247378834990403542967207528194860133520935522344383156980361359574274328691704271613800540224618496000000000000000000000 : Int) = (3353852562875098203900304252466184557246660944538635582345158575752234827561909527478219307292790665976158233231878106673312989428430041973654485727403916796876870317457 : Int) * 42054702760888588178541742849509401679345206272576689315092788973854703826010844536593668484862777839132138393929769542784822324983117125152665695640616960 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogP6) / ((1 : Rat) - (q11EdgeS003G015082P05LogY ^ 2))))) + ((q11EdgeS003G015082P05LogK : Rat) * L2.lo)) = N3.frac (3353852562875098203900304252466184557246660944538635582345158575752234827561909527478219307292790665976158233231878106673312989428430041973654485727403916796876870317457) (4010648990715845887998747143698635261473198535211247378834990403542967207528194860133520935522344383156980361359574274328691704271613800540224618496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (401985685405398257044953005146709199796884262064824003987648990470857213566362816631917035449227803035510396605769184707802109181905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (546164970920631015305736920123498723108379302241255705390815441218892257480660318657060629673542569339378420700386617438763926298482040586398255787540480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (42054702760888588178541742849509401679345206272576689315092788973854703826010844536593668484862777839132138393929769542784822324983117125152665695640616960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((57520007305995601890729902817031208978324390866356335982107758599311928055906695293735512431208658592343874581768895443468715448728 : Int) * 546164970920631015305736920123498723108379302241255705390815441218892257480660318657060629673542569339378420700386617438763926298482040586398255787540480 + (1381885114611636524036649776488881904054969073439339048461482850335106566901964855626863158649925867611747730542034370429867253381984634011 : Int) * 401985685405398257044953005146709199796884262064824003987648990470857213566362816631917035449227803035510396605769184707802109181905) * (42054702760888588178541742849509401679345206272576689315092788973854703826010844536593668484862777839132138393929769542784822324983117125152665695640616960 : Int) = (6017594401696929812814034268444070229815943589272333432422537989529625717049334456246471593248286365472047951235985624612202702756859656959369941533827743 : Int) * 401985685405398257044953005146709199796884262064824003987648990470857213566362816631917035449227803035510396605769184707802109181905 * 546164970920631015305736920123498723108379302241255705390815441218892257480660318657060629673542569339378420700386617438763926298482040586398255787540480 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogP6) / ((1 : Rat) - (q11EdgeS003G015082P05LogY ^ 2))))) = N3.frac (6017594401696929812814034268444070229815943589272333432422537989529625717049334456246471593248286365472047951235985624612202702756859656959369941533827743) (42054702760888588178541742849509401679345206272576689315092788973854703826010844536593668484862777839132138393929769542784822324983117125152665695640616960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (42054702760888588178541742849509401679345206272576689315092788973854703826010844536593668484862777839132138393929769542784822324983117125152665695640616960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1268653113260 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (42054702760888588178541742849509401679345206272576689315092788973854703826010844536593668484862777839132138393929769542784822324983117125152665695640616960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((6017594401696929812814034268444070229815943589272333432422537989529625717049334456246471593248286365472047951235985624612202702756859656959369941533827743 : Int) * 1268653113260 + (1 : Int) * 42054702760888588178541742849509401679345206272576689315092788973854703826010844536593668484862777839132138393929769542784822324983117125152665695640616960) * (42054702760888588178541742849509401679345206272576689315092788973854703826010844536593668484862777839132138393929769542784822324983117125152665695640616960 : Int) = (6017594401730078907961739804748648945188014674619212429189235830088782056287729605814853337051893313383210308019821400869926249379155849758911124701422239 : Int) * 42054702760888588178541742849509401679345206272576689315092788973854703826010844536593668484862777839132138393929769542784822324983117125152665695640616960 * 1268653113260 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogP6) / ((1 : Rat) - (q11EdgeS003G015082P05LogY ^ 2))))) + ((q11EdgeS003G015082P05LogUp - q11EdgeS003G015082P05LogDown) / q11EdgeS003G015082P05LogDown)) = N3.frac (6017594401730078907961739804748648945188014674619212429189235830088782056287729605814853337051893313383210308019821400869926249379155849758911124701422239) (42054702760888588178541742849509401679345206272576689315092788973854703826010844536593668484862777839132138393929769542784822324983117125152665695640616960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G015082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (42054702760888588178541742849509401679345206272576689315092788973854703826010844536593668484862777839132138393929769542784822324983117125152665695640616960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4010648990715845887998747143698635261473198535211247378834990403542967207528194860133520935522344383156980361359574274328691704271613800540224618496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((6017594401730078907961739804748648945188014674619212429189235830088782056287729605814853337051893313383210308019821400869926249379155849758911124701422239 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 42054702760888588178541742849509401679345206272576689315092788973854703826010844536593668484862777839132138393929769542784822324983117125152665695640616960) * (4010648990715845887998747143698635261473198535211247378834990403542967207528194860133520935522344383156980361359574274328691704271613800540224618496000000000000000000000 : Int) = (3353852562878279843142229533141135056553930242711549406777851361496443744885254668407778952966293047241244227366047758014499432596047092325688752306670971080510356654703 : Int) * 42054702760888588178541742849509401679345206272576689315092788973854703826010844536593668484862777839132138393929769542784822324983117125152665695640616960 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogP6) / ((1 : Rat) - (q11EdgeS003G015082P05LogY ^ 2))))) + ((q11EdgeS003G015082P05LogUp - q11EdgeS003G015082P05LogDown) / q11EdgeS003G015082P05LogDown)) + ((q11EdgeS003G015082P05LogK : Rat) * L2.hi)) = N3.frac (3353852562878279843142229533141135056553930242711549406777851361496443744885254668407778952966293047241244227366047758014499432596047092325688752306670971080510356654703) (4010648990715845887998747143698635261473198535211247378834990403542967207528194860133520935522344383156980361359574274328691704271613800540224618496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4010648990715845887998747143698635261473198535211247378834990403542967207528194860133520935522344383156980361359574274328691704271613800540224618496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (919452163294 : Int) * 4010648990715845887998747143698635261473198535211247378834990403542967207528194860133520935522344383156980361359574274328691704271613800540224618496000000000000000000000 ≤ (3353852562875098203900304252466184557246660944538635582345158575752234827561909527478219307292790665976158233231878106673312989428430041973654485727403916796876870317457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 926389380714987015335773377308305268907432716379917098874277880892807323882329096349180008909228578992140791605536159850785839378295968718995282148155635791603938885632 rfl
  have hInt114 : (3353852562875098203900304252466184557246660944538635582345158575752234827561909527478219307292790665976158233231878106673312989428430041973654485727403916796876870317457 : Int) * 1099511627776 < ((919452163294 : Int)+1) * 4010648990715845887998747143698635261473198535211247378834990403542967207528194860133520935522344383156980361359574274328691704271613800540224618496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3084259610000858872662973766390329992565765818831330279960712522650159883645865763784340926613115804164839569754038114477905864893317831821229336347844364208396061114367 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogP6) / ((1 : Rat) - (q11EdgeS003G015082P05LogY ^ 2))))) + ((q11EdgeS003G015082P05LogK : Rat) * L2.lo))) = N3.frac (919452163294) 1099511627776 := root129_rdn_cert (919452163294 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4010648990715845887998747143698635261473198535211247378834990403542967207528194860133520935522344383156980361359574274328691704271613800540224618496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((919452163296 : Int)-1) * 4010648990715845887998747143698635261473198535211247378834990403542967207528194860133520935522344383156980361359574274328691704271613800540224618496000000000000000000000 < (3353852562878279843142229533141135056553930242711549406777851361496443744885254668407778952966293047241244227366047758014499432596047092325688752306670971080510356654703 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 413989731884405146417525675169296431123815996132194324586441728955660945274382005570058129173751762915221518532249563852430778683632447679004852058563794238809495830527 rfl
  have hInt118 : (3353852562878279843142229533141135056553930242711549406777851361496443744885254668407778952966293047241244227366047758014499432596047092325688752306670971080510356654703 : Int) * 1099511627776 ≤ (919452163296 : Int) * 4010648990715845887998747143698635261473198535211247378834990403542967207528194860133520935522344383156980361359574274328691704271613800540224618496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3596659258831440741581221468529338830349382539079053054248548674587306262253812854563462806348592620241758842827324710476260925587981352861219766437436205761190504169472 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogP6) / ((1 : Rat) - (q11EdgeS003G015082P05LogY ^ 2))))) + ((q11EdgeS003G015082P05LogUp - q11EdgeS003G015082P05LogDown) / q11EdgeS003G015082P05LogDown)) + ((q11EdgeS003G015082P05LogK : Rat) * L2.hi))) = N3.frac (919452163296) 1099511627776 := root129_rup_cert (919452163296 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G015082P05LogPositive.lo = N3.frac (459726081647) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G015082P05LogPositive.hi = N3.frac (28732880103) (34359738368) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (919452163294 : Int) * 549755813888 = (459726081647 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogP6) / ((1 : Rat) - (q11EdgeS003G015082P05LogY ^ 2))))) + ((q11EdgeS003G015082P05LogK : Rat) * L2.lo))) = q11EdgeS003G015082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (919452163296 : Int) * 34359738368 = (28732880103 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G015082P05LogY * q11EdgeS003G015082P05LogP6) / ((1 : Rat) - (q11EdgeS003G015082P05LogY ^ 2))))) + ((q11EdgeS003G015082P05LogUp - q11EdgeS003G015082P05LogDown) / q11EdgeS003G015082P05LogDown)) + ((q11EdgeS003G015082P05LogK : Rat) * L2.hi))) = q11EdgeS003G015082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G015082P05LogValue : QI := ⟨((459726081647 : Rat) / 549755813888), ((28732880103 : Rat) / 34359738368)⟩
theorem q11EdgeS003G015082P05LogValue_exact : logI q11EdgeS003G015082P05LogArgument = q11EdgeS003G015082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G015082P05LogArgument q11EdgeS003G015082P05LogK q11EdgeS003G015082P05LogPositive q11EdgeS003G015082P05LogValue q11EdgeS003G015082P05LogK_exact q11EdgeS003G015082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P05LogArgument = N3.frac (14853891200668817711334699939371483005010009) (6436757976683940292625235348358588506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6436757976683940292625235348358588506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6436757976683940292625235348358588506249999 rfl
  have hInt7 : (0 : Int) * 6436757976683940292625235348358588506250000 < (14853891200668817711334699939371483005010009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14853891200668817711334699939371483005010008 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G015082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G015082P05LogPositive.lo = N3.frac (459726081647) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G015082P05LogPositive.hi = N3.frac (28732880103) (34359738368) := rfl
  have hBridge11 : q11EdgeS003G015082P05LogValue.lo = N3.frac (459726081647) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G015082P05LogValue.hi = N3.frac (28732880103) (34359738368) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (459726081647 : Int) * 549755813888 = (459726081647 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G015082P05LogPositive.lo = q11EdgeS003G015082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (28732880103 : Int) * 34359738368 = (28732880103 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS003G015082P05LogPositive.hi = q11EdgeS003G015082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G015082P05AtanMagnitude : Rat := ((3790489008578717241253 : Rat) / 697197444425000000000)
def q11EdgeS003G015082P05AtanReduced : Rat := ((697197444425000000000 : Rat) / 3790489008578717241253)
def q11EdgeS003G015082P05AtanRatio : Rat := ((-58923484169336308309 : Rat) / 932891381102345233236)
def q11EdgeS003G015082P05AtanDown : Rat := ((-69447587689 : Rat) / 1099511627776)
def q11EdgeS003G015082P05AtanUp : Rat := ((-8680948461 : Rat) / 137438953472)
def q11EdgeS003G015082P05AtanIndex : Nat := 1
theorem q11EdgeS003G015082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G015082P05AtanArgument = q11EdgeS003G015082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G015082P05AtanArgument = N3.frac (3790489008578717241253) (697197444425000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (697197444425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 697197444424999999999 rfl
  have hInt5 : (0 : Int) * 697197444425000000000 ≤ (3790489008578717241253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3790489008578717241253 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G015082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G015082P05AtanMagnitude = N3.frac (3790489008578717241253) (697197444425000000000) := rfl
  have hInt8 : (697197444425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (697197444425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3790489008578717241253 : Int) * 697197444425000000000 = (3790489008578717241253 : Int) * 697197444425000000000 := rfl
  have hBridge11 : q11EdgeS003G015082P05AtanArgument = q11EdgeS003G015082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G015082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G015082P05AtanMagnitude = q11EdgeS003G015082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G015082P05AtanMagnitude = N3.frac (3790489008578717241253) (697197444425000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (697197444425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 697197444424999999999 rfl
  have hInt5 : (1 : Int) * 697197444425000000000 < (3790489008578717241253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3093291564153717241252 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G015082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (697197444425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3790489008578717241253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3790489008578717241253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 697197444425000000000 * (3790489008578717241253 : Int) = (697197444425000000000 : Int) * 1 * (3790489008578717241253 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G015082P05AtanMagnitude) = N3.frac (697197444425000000000) (3790489008578717241253) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G015082P05AtanReduced = N3.frac (697197444425000000000) (3790489008578717241253) := rfl
  have hInt14 : (3790489008578717241253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3790489008578717241253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (697197444425000000000 : Int) * 3790489008578717241253 = (697197444425000000000 : Int) * 3790489008578717241253 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G015082P05AtanMagnitude) = q11EdgeS003G015082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G015082P05AtanIndex_exact : atIdx q11EdgeS003G015082P05AtanReduced = q11EdgeS003G015082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G015082P05AtanReduced = N3.frac (697197444425000000000) (3790489008578717241253) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3790489008578717241253 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3790489008578717241252 rfl
  have hInt12 : (1 : Int) * 3790489008578717241253 ≤ (697197444425000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1787090546821282758747 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G015082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3790489008578717241253 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3790489008578717241252 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (697197444425000000000 : Int) * 8 < (3 : Int) * 3790489008578717241253 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5793887470336151723758 rfl
  have hBridge25 : q11EdgeS003G015082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G015082P05AtanIndex]
theorem q11EdgeS003G015082P05AtanRatio_exact : (q11EdgeS003G015082P05AtanReduced - (q11EdgeS003G015082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G015082P05AtanReduced * ((q11EdgeS003G015082P05AtanIndex : Rat) / 4)) = q11EdgeS003G015082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G015082P05AtanReduced = N3.frac (697197444425000000000) (3790489008578717241253) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G015082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G015082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G015082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G015082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3790489008578717241253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15161956034314868965012 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((697197444425000000000 : Int) * 4 - (1 : Int) * 3790489008578717241253) * (15161956034314868965012 : Int) = (-1001699230878717241253 : Int) * 3790489008578717241253 * 4 := rfl
  have hBridge16 : (q11EdgeS003G015082P05AtanReduced - ((q11EdgeS003G015082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1001699230878717241253) (15161956034314868965012) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3790489008578717241253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3790489008578717241253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (697197444425000000000 : Int) * (1 : Int) * (3790489008578717241253 : Int) = (174299361106250000000 : Int) * 3790489008578717241253 * 4 := rfl
  have hBridge22 : (q11EdgeS003G015082P05AtanReduced * ((q11EdgeS003G015082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (174299361106250000000) (3790489008578717241253) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3790489008578717241253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3790489008578717241253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3790489008578717241253 + (174299361106250000000 : Int) * 1) * (3790489008578717241253 : Int) = (3964788369684967241253 : Int) * 1 * 3790489008578717241253 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G015082P05AtanReduced * ((q11EdgeS003G015082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3964788369684967241253) (3790489008578717241253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15161956034314868965012 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3790489008578717241253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (932891381102345233236 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3964788369684967241253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1001699230878717241253 : Int) * 3790489008578717241253 * (932891381102345233236 : Int) = (-58923484169336308309 : Int) * 15161956034314868965012 * (3964788369684967241253 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G015082P05AtanReduced - ((q11EdgeS003G015082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G015082P05AtanReduced * ((q11EdgeS003G015082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-58923484169336308309) (932891381102345233236) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G015082P05AtanRatio = N3.frac (-58923484169336308309) (932891381102345233236) := rfl
  have hInt35 : (932891381102345233236 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (932891381102345233236 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-58923484169336308309 : Int) * 932891381102345233236 = (-58923484169336308309 : Int) * 932891381102345233236 := rfl
  have hBridge38 : ((q11EdgeS003G015082P05AtanReduced - ((q11EdgeS003G015082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G015082P05AtanReduced * ((q11EdgeS003G015082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G015082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G015082P05AtanDown_exact : rdn q11EdgeS003G015082P05AtanRatio = q11EdgeS003G015082P05AtanDown := by
  have hBridge1 : q11EdgeS003G015082P05AtanRatio = N3.frac (-58923484169336308309) (932891381102345233236) := rfl
  have hInt2 : 0 < (932891381102345233236 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-69447587689 : Int) * 932891381102345233236 ≤ (-58923484169336308309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 157106494301083240820 rfl
  have hInt4 : (-58923484169336308309 : Int) * 1099511627776 < ((-69447587689 : Int)+1) * 932891381102345233236 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 775784886801261992415 rfl
  have hBridge5 : (rdn q11EdgeS003G015082P05AtanRatio) = N3.frac (-69447587689) 1099511627776 := root129_rdn_cert (-69447587689 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G015082P05AtanDown = N3.frac (-69447587689) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-69447587689 : Int) * 1099511627776 = (-69447587689 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G015082P05AtanRatio) = q11EdgeS003G015082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G015082P05AtanUp_exact : rup q11EdgeS003G015082P05AtanRatio = q11EdgeS003G015082P05AtanUp := by
  have hBridge1 : q11EdgeS003G015082P05AtanRatio = N3.frac (-58923484169336308309) (932891381102345233236) := rfl
  have hInt2 : 0 < (932891381102345233236 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-69447587688 : Int)-1) * 932891381102345233236 < (-58923484169336308309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157106494301083240819 rfl
  have hInt4 : (-58923484169336308309 : Int) * 1099511627776 ≤ (-69447587688 : Int) * 932891381102345233236 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 775784886801261992416 rfl
  have hBridge5 : (rup q11EdgeS003G015082P05AtanRatio) = N3.frac (-69447587688) 1099511627776 := root129_rup_cert (-69447587688 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G015082P05AtanUp = N3.frac (-8680948461) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-69447587688 : Int) * 137438953472 = (-8680948461 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G015082P05AtanRatio) = q11EdgeS003G015082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G015082P05AtanH0 : Rat := ((8935625653744846799058153356259437208702828260705210535489698477030465510357053569203842063267775247649650068788846829522773 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G015082P05AtanH1 : Rat := ((2461176440489482738850620962265259082147767054785191497621220261937604018480397773311911833157893627 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G015082P05AtanH2 : Rat := ((1220946663548348975900259587277888487792777292960836172348062345520052832693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G015082P05AtanH3 : Rat := ((144241170580452245610707899216950233755662633571615 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G015082P05AtanH4 : Rat := ((13254777308838528822521447 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G015082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G015082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G015082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G015082P05AtanP1 : Rat := ((4822967435821344360721 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G015082P05AtanP2 : Rat := ((23261014886993113435031158800158188167639841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G015082P05AtanP3 : Rat := ((112187117324123294568495289915701717872561034405801606585515085361 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G015082P05AtanP4 : Rat := ((541074813572915245788479031743458415915630934435255866583708406051882850439332290505281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G015082P05AtanP5 : Rat := ((2609586206205274975309135594751484112152017622953730382141027438827248755106032687603406592663387681019467601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G015082P05AtanP6 : Rat := ((12585949293496605045418401289379065825251332606013437326931538611387092553530372187074565693849978191770006844269694717299116500321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G015082P05AtanH6_exact : hsum (-q11EdgeS003G015082P05AtanDown ^ 2) 6 0 = q11EdgeS003G015082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G015082P05AtanDown = N3.frac (-69447587689) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69447587689 : Int) * (-69447587689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4822967435821344360721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P05AtanDown * q11EdgeS003G015082P05AtanDown) = N3.frac (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P05AtanDown ^ 2) = (q11EdgeS003G015082P05AtanDown * q11EdgeS003G015082P05AtanDown) := pow_two q11EdgeS003G015082P05AtanDown
  have hBridge8 : (q11EdgeS003G015082P05AtanDown ^ 2) = N3.frac (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P05AtanDown ^ 2)) = N3.frac (-4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G015082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G015082P05AtanH5_exact : hsum (-q11EdgeS003G015082P05AtanDown ^ 2) 5 1 = q11EdgeS003G015082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G015082P05AtanDown = N3.frac (-69447587689) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69447587689 : Int) * (-69447587689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4822967435821344360721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P05AtanDown * q11EdgeS003G015082P05AtanDown) = N3.frac (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P05AtanDown ^ 2) = (q11EdgeS003G015082P05AtanDown * q11EdgeS003G015082P05AtanDown) := pow_two q11EdgeS003G015082P05AtanDown
  have hBridge8 : (q11EdgeS003G015082P05AtanDown ^ 2) = N3.frac (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P05AtanDown ^ 2)) = N3.frac (-4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4822967435821344360721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P05AtanDown ^ 2)) * q11EdgeS003G015082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G015082P05AtanDown ^ 2)) * q11EdgeS003G015082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G015082P05AtanDown ^ 2)) * q11EdgeS003G015082P05AtanH6)) = q11EdgeS003G015082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P05AtanDown ^ 2) 5 0 q11EdgeS003G015082P05AtanH6 q11EdgeS003G015082P05AtanH5 q11EdgeS003G015082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a8ae57d1c06b9790 : q11EdgeS003G015082P05AtanH4 = N3.frac (13254777308838528822521447) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G015082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P05AtanH4_exact : hsum (-q11EdgeS003G015082P05AtanDown ^ 2) 4 2 = q11EdgeS003G015082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G015082P05AtanDown = N3.frac (-69447587689) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69447587689 : Int) * (-69447587689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4822967435821344360721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P05AtanDown * q11EdgeS003G015082P05AtanDown) = N3.frac (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P05AtanDown ^ 2) = (q11EdgeS003G015082P05AtanDown * q11EdgeS003G015082P05AtanDown) := pow_two q11EdgeS003G015082P05AtanDown
  have hBridge8 : (q11EdgeS003G015082P05AtanDown ^ 2) = N3.frac (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P05AtanDown ^ 2)) = N3.frac (-4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P05AtanH4 = N3.frac (13254777308838528822521447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a8ae57d1c06b9790
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4822967435821344360721 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4822967435821344360721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P05AtanDown ^ 2)) * q11EdgeS003G015082P05AtanH5) = N3.frac (-4822967435821344360721) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4822967435821344360721 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13254777308838528822521447 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G015082P05AtanDown ^ 2)) * q11EdgeS003G015082P05AtanH5)) = N3.frac (13254777308838528822521447) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13254777308838528822521447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13254777308838528822521447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G015082P05AtanDown ^ 2)) * q11EdgeS003G015082P05AtanH5)) = q11EdgeS003G015082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P05AtanDown ^ 2) 4 1 q11EdgeS003G015082P05AtanH5 q11EdgeS003G015082P05AtanH4 q11EdgeS003G015082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f64ad1da13e10f67 : q11EdgeS003G015082P05AtanH3 = N3.frac (144241170580452245610707899216950233755662633571615) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G015082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P05AtanH3_exact : hsum (-q11EdgeS003G015082P05AtanDown ^ 2) 3 3 = q11EdgeS003G015082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G015082P05AtanDown = N3.frac (-69447587689) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69447587689 : Int) * (-69447587689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4822967435821344360721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P05AtanDown * q11EdgeS003G015082P05AtanDown) = N3.frac (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P05AtanDown ^ 2) = (q11EdgeS003G015082P05AtanDown * q11EdgeS003G015082P05AtanDown) := pow_two q11EdgeS003G015082P05AtanDown
  have hBridge8 : (q11EdgeS003G015082P05AtanDown ^ 2) = N3.frac (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P05AtanDown ^ 2)) = N3.frac (-4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P05AtanH3 = N3.frac (144241170580452245610707899216950233755662633571615) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f64ad1da13e10f67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P05AtanH4 = N3.frac (13254777308838528822521447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a8ae57d1c06b9790
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4822967435821344360721 : Int) * (13254777308838528822521447 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-63927359329591898779557031708826455753526883287 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P05AtanDown ^ 2)) * q11EdgeS003G015082P05AtanH4) = N3.frac (-63927359329591898779557031708826455753526883287) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-63927359329591898779557031708826455753526883287 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144241170580452245610707899216950233755662633571615 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G015082P05AtanDown ^ 2)) * q11EdgeS003G015082P05AtanH4)) = N3.frac (144241170580452245610707899216950233755662633571615) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144241170580452245610707899216950233755662633571615 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144241170580452245610707899216950233755662633571615 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G015082P05AtanDown ^ 2)) * q11EdgeS003G015082P05AtanH4)) = q11EdgeS003G015082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P05AtanDown ^ 2) 3 2 q11EdgeS003G015082P05AtanH4 q11EdgeS003G015082P05AtanH3 q11EdgeS003G015082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_de91294bd2f32015 : q11EdgeS003G015082P05AtanH2 = N3.frac (1220946663548348975900259587277888487792777292960836172348062345520052832693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G015082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P05AtanH2_exact : hsum (-q11EdgeS003G015082P05AtanDown ^ 2) 2 4 = q11EdgeS003G015082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G015082P05AtanDown = N3.frac (-69447587689) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69447587689 : Int) * (-69447587689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4822967435821344360721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P05AtanDown * q11EdgeS003G015082P05AtanDown) = N3.frac (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P05AtanDown ^ 2) = (q11EdgeS003G015082P05AtanDown * q11EdgeS003G015082P05AtanDown) := pow_two q11EdgeS003G015082P05AtanDown
  have hBridge8 : (q11EdgeS003G015082P05AtanDown ^ 2) = N3.frac (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P05AtanDown ^ 2)) = N3.frac (-4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P05AtanH2 = N3.frac (1220946663548348975900259587277888487792777292960836172348062345520052832693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_de91294bd2f32015
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P05AtanH3 = N3.frac (144241170580452245610707899216950233755662633571615) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f64ad1da13e10f67
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4822967435821344360721 : Int) * (144241170580452245610707899216950233755662633571615 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-695670468614272900193116147390808735133809514793553126042150395146534415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P05AtanDown ^ 2)) * q11EdgeS003G015082P05AtanH3) = N3.frac (-695670468614272900193116147390808735133809514793553126042150395146534415) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-695670468614272900193116147390808735133809514793553126042150395146534415 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220946663548348975900259587277888487792777292960836172348062345520052832693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G015082P05AtanDown ^ 2)) * q11EdgeS003G015082P05AtanH3)) = N3.frac (1220946663548348975900259587277888487792777292960836172348062345520052832693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220946663548348975900259587277888487792777292960836172348062345520052832693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220946663548348975900259587277888487792777292960836172348062345520052832693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G015082P05AtanDown ^ 2)) * q11EdgeS003G015082P05AtanH3)) = q11EdgeS003G015082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P05AtanDown ^ 2) 2 3 q11EdgeS003G015082P05AtanH3 q11EdgeS003G015082P05AtanH2 q11EdgeS003G015082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_61838970cc651235 : q11EdgeS003G015082P05AtanH1 = N3.frac (2461176440489482738850620962265259082147767054785191497621220261937604018480397773311911833157893627) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G015082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P05AtanH1_exact : hsum (-q11EdgeS003G015082P05AtanDown ^ 2) 1 5 = q11EdgeS003G015082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G015082P05AtanDown = N3.frac (-69447587689) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69447587689 : Int) * (-69447587689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4822967435821344360721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P05AtanDown * q11EdgeS003G015082P05AtanDown) = N3.frac (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P05AtanDown ^ 2) = (q11EdgeS003G015082P05AtanDown * q11EdgeS003G015082P05AtanDown) := pow_two q11EdgeS003G015082P05AtanDown
  have hBridge8 : (q11EdgeS003G015082P05AtanDown ^ 2) = N3.frac (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P05AtanDown ^ 2)) = N3.frac (-4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P05AtanH1 = N3.frac (2461176440489482738850620962265259082147767054785191497621220261937604018480397773311911833157893627) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_61838970cc651235
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P05AtanH2 = N3.frac (1220946663548348975900259587277888487792777292960836172348062345520052832693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_de91294bd2f32015
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4822967435821344360721 : Int) * (1220946663548348975900259587277888487792777292960836172348062345520052832693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5888585999168406315629108360573610218356668536742451667612795097059764796242061964609377253851653 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P05AtanDown ^ 2)) * q11EdgeS003G015082P05AtanH2) = N3.frac (-5888585999168406315629108360573610218356668536742451667612795097059764796242061964609377253851653) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5888585999168406315629108360573610218356668536742451667612795097059764796242061964609377253851653 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461176440489482738850620962265259082147767054785191497621220261937604018480397773311911833157893627 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G015082P05AtanDown ^ 2)) * q11EdgeS003G015082P05AtanH2)) = N3.frac (2461176440489482738850620962265259082147767054785191497621220261937604018480397773311911833157893627) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461176440489482738850620962265259082147767054785191497621220261937604018480397773311911833157893627 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461176440489482738850620962265259082147767054785191497621220261937604018480397773311911833157893627 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G015082P05AtanDown ^ 2)) * q11EdgeS003G015082P05AtanH2)) = q11EdgeS003G015082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P05AtanDown ^ 2) 1 4 q11EdgeS003G015082P05AtanH2 q11EdgeS003G015082P05AtanH1 q11EdgeS003G015082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1e172230cef87098 : q11EdgeS003G015082P05AtanH0 = N3.frac (8935625653744846799058153356259437208702828260705210535489698477030465510357053569203842063267775247649650068788846829522773) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G015082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P05AtanH0_exact : hsum (-q11EdgeS003G015082P05AtanDown ^ 2) 0 6 = q11EdgeS003G015082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G015082P05AtanDown = N3.frac (-69447587689) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69447587689 : Int) * (-69447587689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4822967435821344360721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P05AtanDown * q11EdgeS003G015082P05AtanDown) = N3.frac (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P05AtanDown ^ 2) = (q11EdgeS003G015082P05AtanDown * q11EdgeS003G015082P05AtanDown) := pow_two q11EdgeS003G015082P05AtanDown
  have hBridge8 : (q11EdgeS003G015082P05AtanDown ^ 2) = N3.frac (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P05AtanDown ^ 2)) = N3.frac (-4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P05AtanH0 = N3.frac (8935625653744846799058153356259437208702828260705210535489698477030465510357053569203842063267775247649650068788846829522773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1e172230cef87098
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P05AtanH1 = N3.frac (2461176440489482738850620962265259082147767054785191497621220261937604018480397773311911833157893627) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_61838970cc651235
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4822967435821344360721 : Int) * (2461176440489482738850620962265259082147767054785191497621220261937604018480397773311911833157893627 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-11870173826291464099606574730998935849602311448048936468536193382878499931301170187879085847902338275754422096723235025067 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P05AtanDown ^ 2)) * q11EdgeS003G015082P05AtanH1) = N3.frac (-11870173826291464099606574730998935849602311448048936468536193382878499931301170187879085847902338275754422096723235025067) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-11870173826291464099606574730998935849602311448048936468536193382878499931301170187879085847902338275754422096723235025067 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8935625653744846799058153356259437208702828260705210535489698477030465510357053569203842063267775247649650068788846829522773 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G015082P05AtanDown ^ 2)) * q11EdgeS003G015082P05AtanH1)) = N3.frac (8935625653744846799058153356259437208702828260705210535489698477030465510357053569203842063267775247649650068788846829522773) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8935625653744846799058153356259437208702828260705210535489698477030465510357053569203842063267775247649650068788846829522773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8935625653744846799058153356259437208702828260705210535489698477030465510357053569203842063267775247649650068788846829522773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G015082P05AtanDown ^ 2)) * q11EdgeS003G015082P05AtanH1)) = q11EdgeS003G015082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P05AtanDown ^ 2) 0 5 q11EdgeS003G015082P05AtanH1 q11EdgeS003G015082P05AtanH0 q11EdgeS003G015082P05AtanH1_exact hBridge33
theorem q11EdgeS003G015082P05AtanP0_exact : (q11EdgeS003G015082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G015082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G015082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G015082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_428f9147fa432031 : q11EdgeS003G015082P05AtanP1 = N3.frac (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G015082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P05AtanP1_exact : (q11EdgeS003G015082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G015082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G015082P05AtanP1 = N3.frac (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_428f9147fa432031
  have hBridge2 : q11EdgeS003G015082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G015082P05AtanDown = N3.frac (-69447587689) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-69447587689 : Int) * (-69447587689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4822967435821344360721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P05AtanDown * q11EdgeS003G015082P05AtanDown) = N3.frac (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P05AtanDown ^ 2) = (q11EdgeS003G015082P05AtanDown * q11EdgeS003G015082P05AtanDown) := pow_two q11EdgeS003G015082P05AtanDown
  have hBridge10 : (q11EdgeS003G015082P05AtanDown ^ 2) = N3.frac (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4822967435821344360721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4822967435821344360721 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P05AtanP0 * (q11EdgeS003G015082P05AtanDown ^ 2)) = N3.frac (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4822967435821344360721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4822967435821344360721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P05AtanP0 * (q11EdgeS003G015082P05AtanDown ^ 2)) = q11EdgeS003G015082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P05AtanDown ^ 2) 0 q11EdgeS003G015082P05AtanP0 q11EdgeS003G015082P05AtanP1 q11EdgeS003G015082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cfc0a7dfecec36c2 : q11EdgeS003G015082P05AtanP2 = N3.frac (23261014886993113435031158800158188167639841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G015082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P05AtanP2_exact : (q11EdgeS003G015082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G015082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G015082P05AtanP2 = N3.frac (23261014886993113435031158800158188167639841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cfc0a7dfecec36c2
  have hBridge2 : q11EdgeS003G015082P05AtanP1 = N3.frac (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_428f9147fa432031
  have hBridge3 : q11EdgeS003G015082P05AtanDown = N3.frac (-69447587689) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-69447587689 : Int) * (-69447587689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4822967435821344360721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P05AtanDown * q11EdgeS003G015082P05AtanDown) = N3.frac (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P05AtanDown ^ 2) = (q11EdgeS003G015082P05AtanDown * q11EdgeS003G015082P05AtanDown) := pow_two q11EdgeS003G015082P05AtanDown
  have hBridge10 : (q11EdgeS003G015082P05AtanDown ^ 2) = N3.frac (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4822967435821344360721 : Int) * (4822967435821344360721 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (23261014886993113435031158800158188167639841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P05AtanP1 * (q11EdgeS003G015082P05AtanDown ^ 2)) = N3.frac (23261014886993113435031158800158188167639841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23261014886993113435031158800158188167639841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (23261014886993113435031158800158188167639841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P05AtanP1 * (q11EdgeS003G015082P05AtanDown ^ 2)) = q11EdgeS003G015082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P05AtanDown ^ 2) 1 q11EdgeS003G015082P05AtanP1 q11EdgeS003G015082P05AtanP2 q11EdgeS003G015082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_04ebd5543839a90d : q11EdgeS003G015082P05AtanP3 = N3.frac (112187117324123294568495289915701717872561034405801606585515085361) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G015082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P05AtanP3_exact : (q11EdgeS003G015082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G015082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G015082P05AtanP3 = N3.frac (112187117324123294568495289915701717872561034405801606585515085361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_04ebd5543839a90d
  have hBridge2 : q11EdgeS003G015082P05AtanP2 = N3.frac (23261014886993113435031158800158188167639841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cfc0a7dfecec36c2
  have hBridge3 : q11EdgeS003G015082P05AtanDown = N3.frac (-69447587689) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-69447587689 : Int) * (-69447587689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4822967435821344360721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P05AtanDown * q11EdgeS003G015082P05AtanDown) = N3.frac (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P05AtanDown ^ 2) = (q11EdgeS003G015082P05AtanDown * q11EdgeS003G015082P05AtanDown) := pow_two q11EdgeS003G015082P05AtanDown
  have hBridge10 : (q11EdgeS003G015082P05AtanDown ^ 2) = N3.frac (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23261014886993113435031158800158188167639841 : Int) * (4822967435821344360721 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (112187117324123294568495289915701717872561034405801606585515085361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P05AtanP2 * (q11EdgeS003G015082P05AtanDown ^ 2)) = N3.frac (112187117324123294568495289915701717872561034405801606585515085361) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (112187117324123294568495289915701717872561034405801606585515085361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (112187117324123294568495289915701717872561034405801606585515085361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P05AtanP2 * (q11EdgeS003G015082P05AtanDown ^ 2)) = q11EdgeS003G015082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P05AtanDown ^ 2) 2 q11EdgeS003G015082P05AtanP2 q11EdgeS003G015082P05AtanP3 q11EdgeS003G015082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_62437e2a3d95b088 : q11EdgeS003G015082P05AtanP4 = N3.frac (541074813572915245788479031743458415915630934435255866583708406051882850439332290505281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G015082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P05AtanP4_exact : (q11EdgeS003G015082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G015082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G015082P05AtanP4 = N3.frac (541074813572915245788479031743458415915630934435255866583708406051882850439332290505281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_62437e2a3d95b088
  have hBridge2 : q11EdgeS003G015082P05AtanP3 = N3.frac (112187117324123294568495289915701717872561034405801606585515085361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_04ebd5543839a90d
  have hBridge3 : q11EdgeS003G015082P05AtanDown = N3.frac (-69447587689) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-69447587689 : Int) * (-69447587689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4822967435821344360721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P05AtanDown * q11EdgeS003G015082P05AtanDown) = N3.frac (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P05AtanDown ^ 2) = (q11EdgeS003G015082P05AtanDown * q11EdgeS003G015082P05AtanDown) := pow_two q11EdgeS003G015082P05AtanDown
  have hBridge10 : (q11EdgeS003G015082P05AtanDown ^ 2) = N3.frac (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (112187117324123294568495289915701717872561034405801606585515085361 : Int) * (4822967435821344360721 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (541074813572915245788479031743458415915630934435255866583708406051882850439332290505281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P05AtanP3 * (q11EdgeS003G015082P05AtanDown ^ 2)) = N3.frac (541074813572915245788479031743458415915630934435255866583708406051882850439332290505281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (541074813572915245788479031743458415915630934435255866583708406051882850439332290505281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (541074813572915245788479031743458415915630934435255866583708406051882850439332290505281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P05AtanP3 * (q11EdgeS003G015082P05AtanDown ^ 2)) = q11EdgeS003G015082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P05AtanDown ^ 2) 3 q11EdgeS003G015082P05AtanP3 q11EdgeS003G015082P05AtanP4 q11EdgeS003G015082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_23bdd03d83fec849 : q11EdgeS003G015082P05AtanP5 = N3.frac (2609586206205274975309135594751484112152017622953730382141027438827248755106032687603406592663387681019467601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G015082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P05AtanP5_exact : (q11EdgeS003G015082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G015082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G015082P05AtanP5 = N3.frac (2609586206205274975309135594751484112152017622953730382141027438827248755106032687603406592663387681019467601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_23bdd03d83fec849
  have hBridge2 : q11EdgeS003G015082P05AtanP4 = N3.frac (541074813572915245788479031743458415915630934435255866583708406051882850439332290505281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_62437e2a3d95b088
  have hBridge3 : q11EdgeS003G015082P05AtanDown = N3.frac (-69447587689) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-69447587689 : Int) * (-69447587689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4822967435821344360721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P05AtanDown * q11EdgeS003G015082P05AtanDown) = N3.frac (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P05AtanDown ^ 2) = (q11EdgeS003G015082P05AtanDown * q11EdgeS003G015082P05AtanDown) := pow_two q11EdgeS003G015082P05AtanDown
  have hBridge10 : (q11EdgeS003G015082P05AtanDown ^ 2) = N3.frac (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (541074813572915245788479031743458415915630934435255866583708406051882850439332290505281 : Int) * (4822967435821344360721 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2609586206205274975309135594751484112152017622953730382141027438827248755106032687603406592663387681019467601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P05AtanP4 * (q11EdgeS003G015082P05AtanDown ^ 2)) = N3.frac (2609586206205274975309135594751484112152017622953730382141027438827248755106032687603406592663387681019467601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2609586206205274975309135594751484112152017622953730382141027438827248755106032687603406592663387681019467601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2609586206205274975309135594751484112152017622953730382141027438827248755106032687603406592663387681019467601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P05AtanP4 * (q11EdgeS003G015082P05AtanDown ^ 2)) = q11EdgeS003G015082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P05AtanDown ^ 2) 4 q11EdgeS003G015082P05AtanP4 q11EdgeS003G015082P05AtanP5 q11EdgeS003G015082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f0506b12dedad703 : q11EdgeS003G015082P05AtanP6 = N3.frac (12585949293496605045418401289379065825251332606013437326931538611387092553530372187074565693849978191770006844269694717299116500321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G015082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P05AtanP6_exact : (q11EdgeS003G015082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G015082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G015082P05AtanP6 = N3.frac (12585949293496605045418401289379065825251332606013437326931538611387092553530372187074565693849978191770006844269694717299116500321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f0506b12dedad703
  have hBridge2 : q11EdgeS003G015082P05AtanP5 = N3.frac (2609586206205274975309135594751484112152017622953730382141027438827248755106032687603406592663387681019467601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_23bdd03d83fec849
  have hBridge3 : q11EdgeS003G015082P05AtanDown = N3.frac (-69447587689) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-69447587689 : Int) * (-69447587689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4822967435821344360721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P05AtanDown * q11EdgeS003G015082P05AtanDown) = N3.frac (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P05AtanDown ^ 2) = (q11EdgeS003G015082P05AtanDown * q11EdgeS003G015082P05AtanDown) := pow_two q11EdgeS003G015082P05AtanDown
  have hBridge10 : (q11EdgeS003G015082P05AtanDown ^ 2) = N3.frac (4822967435821344360721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2609586206205274975309135594751484112152017622953730382141027438827248755106032687603406592663387681019467601 : Int) * (4822967435821344360721 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (12585949293496605045418401289379065825251332606013437326931538611387092553530372187074565693849978191770006844269694717299116500321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P05AtanP5 * (q11EdgeS003G015082P05AtanDown ^ 2)) = N3.frac (12585949293496605045418401289379065825251332606013437326931538611387092553530372187074565693849978191770006844269694717299116500321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12585949293496605045418401289379065825251332606013437326931538611387092553530372187074565693849978191770006844269694717299116500321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (12585949293496605045418401289379065825251332606013437326931538611387092553530372187074565693849978191770006844269694717299116500321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P05AtanP5 * (q11EdgeS003G015082P05AtanDown ^ 2)) = q11EdgeS003G015082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P05AtanDown ^ 2) 5 q11EdgeS003G015082P05AtanP5 q11EdgeS003G015082P05AtanP6 q11EdgeS003G015082P05AtanP5_exact hBridge19
def q11EdgeS003G015082P05AtanSeries : QI := ⟨((-9752706092784108583593519707066937587882001366220599642055576511260155890194536946895781462058514673920033570129973810407731466524560714219564808507487951045521 : Rat) / (45045 * 2 ^ 520)), ((-9752706092643483362882282575771734674290807108258819896606886557623778267468554209939425163668214007900977675993284214356873232976183319064214567688618163256431 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G015082P05AtanShifted : QI := ⟨((2682116914797804561245543065436227161368950136759270612038394818439333978412370144045110713693751318336266956218557835248139568649098705112511299570847514764228700800336878399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2682116914811215627398159751484332995204795509861115504818755199254013392674393721112997933226379194893323058318003637601026774335191716053600204978592592279795278435565348033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G015082P05AtanPositive : QI := ⟨((20479256063649281302574808876381065461724637304070811053069027127418603761510307931495608014473508156593353767679849456809202441124540379353503567000022351863689641296580664127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20479256063662692368801150502395512150827854742119455547755186828715288102493468938401440407435660315812768320433705435541520492153896361993897568068322133144299810694440854721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G015082P05AtanValue : QI := ⟨((763553696363 : Rat) / 549755813888), ((190888424091 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_c68ff8be145c0d09 : q11EdgeS003G015082P05AtanSeries.lo = N3.frac (-9752706092784108583593519707066937587882001366220599642055576511260155890194536946895781462058514673920033570129973810407731466524560714219564808507487951045521) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc771463e086dac1 : q11EdgeS003G015082P05AtanSeries.hi = N3.frac (-9752706092643483362882282575771734674290807108258819896606886557623778267468554209939425163668214007900977675993284214356873232976183319064214567688618163256431) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P05AtanSeries_exact : atser q11EdgeS003G015082P05AtanRatio = q11EdgeS003G015082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G015082P05AtanRatio q11EdgeS003G015082P05AtanDown q11EdgeS003G015082P05AtanUp q11EdgeS003G015082P05AtanH0 q11EdgeS003G015082P05AtanP6 q11EdgeS003G015082P05AtanSeries
    q11EdgeS003G015082P05AtanDown_exact q11EdgeS003G015082P05AtanUp_exact q11EdgeS003G015082P05AtanH0_exact q11EdgeS003G015082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P05AtanDown = N3.frac (-69447587689) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G015082P05AtanUp = N3.frac (-8680948461) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G015082P05AtanH0 = N3.frac (8935625653744846799058153356259437208702828260705210535489698477030465510357053569203842063267775247649650068788846829522773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1e172230cef87098
  have hBridge7 : q11EdgeS003G015082P05AtanP6 = N3.frac (12585949293496605045418401289379065825251332606013437326931538611387092553530372187074565693849978191770006844269694717299116500321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f0506b12dedad703
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-69447587689 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69447587688 rfl
  have hBridge11 : q11EdgeS003G015082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-69447587689 : Int) * (8935625653744846799058153356259437208702828260705210535489698477030465510357053569203842063267775247649650068788846829522773 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-620557646144523199309462067819236922585179059577632461642627481539743005855011615446954251604495507399092764302378322218472411939941597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G015082P05AtanDown * q11EdgeS003G015082P05AtanH0) = N3.frac (-620557646144523199309462067819236922585179059577632461642627481539743005855011615446954251604495507399092764302378322218472411939941597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G015082P05AtanDown) = N3.frac (69447587689) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-69447587689) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (69447587689 : Int) * (12585949293496605045418401289379065825251332606013437326931538611387092553530372187074565693849978191770006844269694717299116500321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (874063817209413076315494251238343338260045071620223077474383789013994404034059448986667613405237488483685208437549791044890458398269444148169 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G015082P05AtanDown) * q11EdgeS003G015082P05AtanP6) = N3.frac (874063817209413076315494251238343338260045071620223077474383789013994404034059448986667613405237488483685208437549791044890458398269444148169) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (874063817209413076315494251238343338260045071620223077474383789013994404034059448986667613405237488483685208437549791044890458398269444148169 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (874063817209413076315494251238343338260045071620223077474383789013994404034059448986667613405237488483685208437549791044890458398269444148169 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G015082P05AtanDown) * q11EdgeS003G015082P05AtanP6) / (13 : Rat)) = N3.frac (874063817209413076315494251238343338260045071620223077474383789013994404034059448986667613405237488483685208437549791044890458398269444148169) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-620557646144523199309462067819236922585179059577632461642627481539743005855011615446954251604495507399092764302378322218472411939941597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (874063817209413076315494251238343338260045071620223077474383789013994404034059448986667613405237488483685208437549791044890458398269444148169 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-9752706092784108583593519707066937587882001366220599642055576511260155890194536946895781462058514673920033570129973810407731466524560714219564808507487951045521 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G015082P05AtanDown * q11EdgeS003G015082P05AtanH0) - (((-q11EdgeS003G015082P05AtanDown) * q11EdgeS003G015082P05AtanP6) / (13 : Rat))) = N3.frac (-9752706092784108583593519707066937587882001366220599642055576511260155890194536946895781462058514673920033570129973810407731466524560714219564808507487951045521) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-620557646144523199309462067819236922585179059577632461642627481539743005855011615446954251604495507399092764302378322218472411939941597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (874063817209413076315494251238343338260045071620223077474383789013994404034059448986667613405237488483685208437549791044890458398269444148169 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-9752706092784102526331266445834318721506840284501265499943230183114228992714879079914561506026533196313472671834178618469236994304508773128688108500240004234351 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G015082P05AtanDown * q11EdgeS003G015082P05AtanH0) + (((-q11EdgeS003G015082P05AtanDown) * q11EdgeS003G015082P05AtanP6) / (13 : Rat))) = N3.frac (-9752706092784102526331266445834318721506840284501265499943230183114228992714879079914561506026533196313472671834178618469236994304508773128688108500240004234351) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-8680948461 : Int) * 1099511627776 - (-69447587689 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G015082P05AtanUp - q11EdgeS003G015082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-9752706092784102526331266445834318721506840284501265499943230183114228992714879079914561506026533196313472671834178618469236994304508773128688108500240004234351 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-9752706092643483362882282575771734674290807108258819896606886557623778267468554209939425163668214007900977675993284214356873232976183319064214567688618163256431 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G015082P05AtanDown * q11EdgeS003G015082P05AtanH0) + (((-q11EdgeS003G015082P05AtanDown) * q11EdgeS003G015082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G015082P05AtanUp - q11EdgeS003G015082P05AtanDown)) = N3.frac (-9752706092643483362882282575771734674290807108258819896606886557623778267468554209939425163668214007900977675993284214356873232976183319064214567688618163256431) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G015082P05AtanSeries.lo = N3.frac (-9752706092784108583593519707066937587882001366220599642055576511260155890194536946895781462058514673920033570129973810407731466524560714219564808507487951045521) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c68ff8be145c0d09
  have hBridge53 : q11EdgeS003G015082P05AtanSeries.hi = N3.frac (-9752706092643483362882282575771734674290807108258819896606886557623778267468554209939425163668214007900977675993284214356873232976183319064214567688618163256431) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc771463e086dac1
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-9752706092784108583593519707066937587882001366220599642055576511260155890194536946895781462058514673920033570129973810407731466524560714219564808507487951045521 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-9752706092784108583593519707066937587882001366220599642055576511260155890194536946895781462058514673920033570129973810407731466524560714219564808507487951045521 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G015082P05AtanDown * q11EdgeS003G015082P05AtanH0) - (((-q11EdgeS003G015082P05AtanDown) * q11EdgeS003G015082P05AtanP6) / (13 : Rat))) = q11EdgeS003G015082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-9752706092643483362882282575771734674290807108258819896606886557623778267468554209939425163668214007900977675993284214356873232976183319064214567688618163256431 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-9752706092643483362882282575771734674290807108258819896606886557623778267468554209939425163668214007900977675993284214356873232976183319064214567688618163256431 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G015082P05AtanDown * q11EdgeS003G015082P05AtanH0) + (((-q11EdgeS003G015082P05AtanDown) * q11EdgeS003G015082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G015082P05AtanUp - q11EdgeS003G015082P05AtanDown)) = q11EdgeS003G015082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b616f91524fe7706 : q11EdgeS003G015082P05AtanShifted.lo = N3.frac (2682116914797804561245543065436227161368950136759270612038394818439333978412370144045110713693751318336266956218557835248139568649098705112511299570847514764228700800336878399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5111c102227ce67f : q11EdgeS003G015082P05AtanShifted.hi = N3.frac (2682116914811215627398159751484332995204795509861115504818755199254013392674393721112997933226379194893323058318003637601026774335191716053600204978592592279795278435565348033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P05AtanShifted_exact : atanS q11EdgeS003G015082P05AtanReduced = q11EdgeS003G015082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G015082P05AtanReduced q11EdgeS003G015082P05AtanRatio q11EdgeS003G015082P05AtanIndex q11EdgeS003G015082P05AtanSeries q11EdgeS003G015082P05AtanShifted
    q11EdgeS003G015082P05AtanIndex_exact q11EdgeS003G015082P05AtanRatio_exact q11EdgeS003G015082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G015082P05AtanSeries.lo = N3.frac (-9752706092784108583593519707066937587882001366220599642055576511260155890194536946895781462058514673920033570129973810407731466524560714219564808507487951045521) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c68ff8be145c0d09
  have hBridge9 : q11EdgeS003G015082P05AtanSeries.hi = N3.frac (-9752706092643483362882282575771734674290807108258819896606886557623778267468554209939425163668214007900977675993284214356873232976183319064214567688618163256431) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc771463e086dac1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-9752706092784108583593519707066937587882001366220599642055576511260155890194536946895781462058514673920033570129973810407731466524560714219564808507487951045521 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2682116914797804561245543065436227161368950136759270612038394818439333978412370144045110713693751318336266956218557835248139568649098705112511299570847514764228700800336878399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G015082P05AtanSeries.lo) = N3.frac (2682116914797804561245543065436227161368950136759270612038394818439333978412370144045110713693751318336266956218557835248139568649098705112511299570847514764228700800336878399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-9752706092643483362882282575771734674290807108258819896606886557623778267468554209939425163668214007900977675993284214356873232976183319064214567688618163256431 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2682116914811215627398159751484332995204795509861115504818755199254013392674393721112997933226379194893323058318003637601026774335191716053600204978592592279795278435565348033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G015082P05AtanSeries.hi) = N3.frac (2682116914811215627398159751484332995204795509861115504818755199254013392674393721112997933226379194893323058318003637601026774335191716053600204978592592279795278435565348033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G015082P05AtanShifted.lo = N3.frac (2682116914797804561245543065436227161368950136759270612038394818439333978412370144045110713693751318336266956218557835248139568649098705112511299570847514764228700800336878399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b616f91524fe7706
  have hBridge21 : q11EdgeS003G015082P05AtanShifted.hi = N3.frac (2682116914811215627398159751484332995204795509861115504818755199254013392674393721112997933226379194893323058318003637601026774335191716053600204978592592279795278435565348033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5111c102227ce67f
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2682116914797804561245543065436227161368950136759270612038394818439333978412370144045110713693751318336266956218557835248139568649098705112511299570847514764228700800336878399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2682116914797804561245543065436227161368950136759270612038394818439333978412370144045110713693751318336266956218557835248139568649098705112511299570847514764228700800336878399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G015082P05AtanSeries.lo) = q11EdgeS003G015082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2682116914811215627398159751484332995204795509861115504818755199254013392674393721112997933226379194893323058318003637601026774335191716053600204978592592279795278435565348033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2682116914811215627398159751484332995204795509861115504818755199254013392674393721112997933226379194893323058318003637601026774335191716053600204978592592279795278435565348033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G015082P05AtanSeries.hi) = q11EdgeS003G015082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G015082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ce8b3201ef7b241b : q11EdgeS003G015082P05AtanPositive.lo = N3.frac (20479256063649281302574808876381065461724637304070811053069027127418603761510307931495608014473508156593353767679849456809202441124540379353503567000022351863689641296580664127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0c47390b1d0887cb : q11EdgeS003G015082P05AtanPositive.hi = N3.frac (20479256063662692368801150502395512150827854742119455547755186828715288102493468938401440407435660315812768320433705435541520492153896361993897568068322133144299810694440854721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P05AtanPositive_exact : atanP q11EdgeS003G015082P05AtanMagnitude = q11EdgeS003G015082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G015082P05AtanMagnitude q11EdgeS003G015082P05AtanReduced q11EdgeS003G015082P05AtanShifted q11EdgeS003G015082P05AtanPositive
    q11EdgeS003G015082P05AtanReduced_exact q11EdgeS003G015082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P05AtanMagnitude = N3.frac (3790489008578717241253) (697197444425000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (697197444425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 697197444424999999999 rfl
  have hInt7 : (1 : Int) * 697197444425000000000 < (3790489008578717241253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3093291564153717241252 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G015082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G015082P05AtanShifted.lo = N3.frac (2682116914797804561245543065436227161368950136759270612038394818439333978412370144045110713693751318336266956218557835248139568649098705112511299570847514764228700800336878399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b616f91524fe7706
  have hBridge24 : q11EdgeS003G015082P05AtanShifted.hi = N3.frac (2682116914811215627398159751484332995204795509861115504818755199254013392674393721112997933226379194893323058318003637601026774335191716053600204978592592279795278435565348033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5111c102227ce67f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2682116914811215627398159751484332995204795509861115504818755199254013392674393721112997933226379194893323058318003637601026774335191716053600204978592592279795278435565348033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20479256063649281302574808876381065461724637304070811053069027127418603761510307931495608014473508156593353767679849456809202441124540379353503567000022351863689641296580664127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G015082P05AtanShifted.hi) = N3.frac (20479256063649281302574808876381065461724637304070811053069027127418603761510307931495608014473508156593353767679849456809202441124540379353503567000022351863689641296580664127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2682116914797804561245543065436227161368950136759270612038394818439333978412370144045110713693751318336266956218557835248139568649098705112511299570847514764228700800336878399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20479256063662692368801150502395512150827854742119455547755186828715288102493468938401440407435660315812768320433705435541520492153896361993897568068322133144299810694440854721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G015082P05AtanShifted.lo) = N3.frac (20479256063662692368801150502395512150827854742119455547755186828715288102493468938401440407435660315812768320433705435541520492153896361993897568068322133144299810694440854721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G015082P05AtanPositive.lo = N3.frac (20479256063649281302574808876381065461724637304070811053069027127418603761510307931495608014473508156593353767679849456809202441124540379353503567000022351863689641296580664127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce8b3201ef7b241b
  have hBridge46 : q11EdgeS003G015082P05AtanPositive.hi = N3.frac (20479256063662692368801150502395512150827854742119455547755186828715288102493468938401440407435660315812768320433705435541520492153896361993897568068322133144299810694440854721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c47390b1d0887cb
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20479256063649281302574808876381065461724637304070811053069027127418603761510307931495608014473508156593353767679849456809202441124540379353503567000022351863689641296580664127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20479256063649281302574808876381065461724637304070811053069027127418603761510307931495608014473508156593353767679849456809202441124540379353503567000022351863689641296580664127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G015082P05AtanShifted.hi) = q11EdgeS003G015082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20479256063662692368801150502395512150827854742119455547755186828715288102493468938401440407435660315812768320433705435541520492153896361993897568068322133144299810694440854721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20479256063662692368801150502395512150827854742119455547755186828715288102493468938401440407435660315812768320433705435541520492153896361993897568068322133144299810694440854721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G015082P05AtanShifted.lo) = q11EdgeS003G015082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G015082P05AtanValue_exact : atanI q11EdgeS003G015082P05AtanArgument = q11EdgeS003G015082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G015082P05AtanArgument q11EdgeS003G015082P05AtanMagnitude q11EdgeS003G015082P05AtanPositive q11EdgeS003G015082P05AtanValue
    q11EdgeS003G015082P05AtanMagnitude_exact q11EdgeS003G015082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P05AtanArgument = N3.frac (3790489008578717241253) (697197444425000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (697197444425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 697197444424999999999 rfl
  have hInt7 : (0 : Int) * 697197444425000000000 ≤ (3790489008578717241253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3790489008578717241253 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G015082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G015082P05AtanPositive.lo = N3.frac (20479256063649281302574808876381065461724637304070811053069027127418603761510307931495608014473508156593353767679849456809202441124540379353503567000022351863689641296580664127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce8b3201ef7b241b
  have hBridge10 : q11EdgeS003G015082P05AtanPositive.hi = N3.frac (20479256063662692368801150502395512150827854742119455547755186828715288102493468938401440407435660315812768320433705435541520492153896361993897568068322133144299810694440854721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c47390b1d0887cb
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1527107392726 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20479256063649281302574808876381065461724637304070811053069027127418603761510307931495608014473508156593353767679849456809202441124540379353503567000022351863689641296580664127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8608010572654143947063253010080794430703082887885026766088283304011368557807594010747736054285762410202774870009523058014118536608226207445238852436077379272957197164899991552 rfl
  have hInt13 : (20479256063649281302574808876381065461724637304070811053069027127418603761510307931495608014473508156593353767679849456809202441124540379353503567000022351863689641296580664127 : Int) * 1099511627776 < ((1527107392726 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6136977420614027106411159979279125950456781208515958578139202663577666128097262521723954076596272865683394198643071281846900595502714545563479500090266812727042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G015082P05AtanPositive.lo) = N3.frac (1527107392726) 1099511627776 := root129_rdn_cert (1527107392726 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1527107392728 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20479256063662692368801150502395512150827854742119455547755186828715288102493468938401440407435660315812768320433705435541520492153896361993897568068322133144299810694440854721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8608645836122591762199746448573281037276764214204476852872135002467520780825689012321252866935347574451816437997585983188128238400892019028295968498194368413317128443444330495 rfl
  have hInt17 : (20479256063662692368801150502395512150827854742119455547755186828715288102493468938401440407435660315812768320433705435541520492153896361993897568068322133144299810694440854721 : Int) * 1099511627776 ≤ (1527107392728 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6136342157145579291274666540786639343883099882196508491355350965121513905079167520150437263946687701434352630655008356672890893710048733980422384028149823586682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G015082P05AtanPositive.hi) = N3.frac (1527107392728) 1099511627776 := root129_rup_cert (1527107392728 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G015082P05AtanValue.lo = N3.frac (763553696363) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G015082P05AtanValue.hi = N3.frac (190888424091) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1527107392726 : Int) * 549755813888 = (763553696363 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G015082P05AtanPositive.lo) = q11EdgeS003G015082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1527107392728 : Int) * 137438953472 = (190888424091 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G015082P05AtanPositive.hi) = q11EdgeS003G015082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G015082P05 : EV := ⟨⟨((-536209540115 : Rat) / 1099511627776), ((-33513096257 : Rat) / 68719476736)⟩, ⟨((459726081647 : Rat) / 1099511627776), ((28732880103 : Rat) / 68719476736)⟩, ⟨((763553696363 : Rat) / 549755813888), ((190888424091 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G015082P05AtU_exact : edge q11EdgeS003G015082P05U q11EdgeS003G015082Y = q11EdgeS003G015082P05 := by
  refine q11Edge082_exact q11EdgeS003G015082P05U q11EdgeS003G015082Y q11EdgeS003G015082P05LogArgument q11EdgeS003G015082P05AtanArgument q11EdgeS003G015082P05LogValue q11EdgeS003G015082P05AtanValue q11EdgeS003G015082P05
    q11EdgeS003G015082P05LogArgument_exact q11EdgeS003G015082P05AtanArgument_exact q11EdgeS003G015082P05LogValue_exact q11EdgeS003G015082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P05U = N3.frac (3790489008578717241253) (2537076659599378422500) := rfl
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
  have hInt17 : 0 < (2537076659599378422500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2537076659599378422499 rfl
  have hInt18 : (0 : Int) * 2537076659599378422500 ≤ (3790489008578717241253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3790489008578717241253 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G015082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1014830663839751369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1014830663839751368 rfl
  have hInt22 : (0 : Int) * 1014830663839751369 ≤ (278878977770000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 278878977770000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G015082P05LogValue.lo = N3.frac (459726081647) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G015082P05LogValue.hi = N3.frac (28732880103) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (459726081647 : Int) * (1099511627776 : Int) = (459726081647 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P05LogValue.lo) = N3.frac (459726081647) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (28732880103 : Int) * (68719476736 : Int) = (28732880103 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P05LogValue.hi) = N3.frac (28732880103) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G015082P05AtanValue.lo = N3.frac (763553696363) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G015082P05AtanValue.hi = N3.frac (190888424091) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((459726081647 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-639785546129 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P05LogValue.lo) - (1 : Rat)) = N3.frac (-639785546129) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2537076659599378422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2789545287788609225360786063360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3790489008578717241253 : Int) * (-639785546129 : Int) * (2789545287788609225360786063360000 : Int) = (-2425100080449506376281318853259637 : Int) * 2537076659599378422500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P05LogValue.lo) - (1 : Rat))) = N3.frac (-2425100080449506376281318853259637) (2789545287788609225360786063360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4358664512169701914626228224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (278878977770000000 : Int) * (763553696363 : Int) * (4358664512169701914626228224 : Int) = (1663586518079831303519609375 : Int) * 1014830663839751369 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G015082Y * q11EdgeS003G015082P05AtanValue.lo) = N3.frac (1663586518079831303519609375) (4358664512169701914626228224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2789545287788609225360786063360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4358664512169701914626228224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2789545287788609225360786063360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2425100080449506376281318853259637 : Int) * 4358664512169701914626228224 + (1663586518079831303519609375 : Int) * 2789545287788609225360786063360000) * (2789545287788609225360786063360000 : Int) = (-1360404708878414342028768853259637 : Int) * 2789545287788609225360786063360000 * 4358664512169701914626228224 := rfl
  have hBridge57 : ((q11EdgeS003G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P05AtanValue.lo)) = N3.frac (-1360404708878414342028768853259637) (2789545287788609225360786063360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((28732880103 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-39986596633 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P05LogValue.hi) - (1 : Rat)) = N3.frac (-39986596633) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2537076659599378422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (174346580486788076585049128960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3790489008578717241253 : Int) * (-39986596633 : Int) * (174346580486788076585049128960000 : Int) = (-151568755027857242954546258501149 : Int) * 2537076659599378422500 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS003G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P05LogValue.hi) - (1 : Rat))) = N3.frac (-151568755027857242954546258501149) (174346580486788076585049128960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1089666128042425478656557056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (278878977770000000 : Int) * (190888424091 : Int) * (1089666128042425478656557056 : Int) = (415896629520502511383359375 : Int) * 1014830663839751369 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G015082Y * q11EdgeS003G015082P05AtanValue.hi) = N3.frac (415896629520502511383359375) (1089666128042425478656557056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (174346580486788076585049128960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1089666128042425478656557056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (174346580486788076585049128960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-151568755027857242954546258501149 : Int) * 1089666128042425478656557056 + (415896629520502511383359375 : Int) * 174346580486788076585049128960000) * (174346580486788076585049128960000 : Int) = (-85025294304576841133208758501149 : Int) * 174346580486788076585049128960000 * 1089666128042425478656557056 := rfl
  have hBridge77 : ((q11EdgeS003G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P05AtanValue.hi)) = N3.frac (-85025294304576841133208758501149) (174346580486788076585049128960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2789545287788609225360786063360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-536209540115 : Int) * 2789545287788609225360786063360000 ≤ (-1360404708878414342028768853259637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2054725592317837920414490257522688 rfl
  have hInt80 : (-1360404708878414342028768853259637 : Int) * 1099511627776 < ((-536209540115 : Int)+1) * 2789545287788609225360786063360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 734819695470771304946295805837311 rfl
  have hBridge81 : (rdn ((q11EdgeS003G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P05AtanValue.lo))) = N3.frac (-536209540115) 1099511627776 := root129_rdn_cert (-536209540115 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (174346580486788076585049128960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-536209540112 : Int)-1) * 174346580486788076585049128960000 < (-85025294304576841133208758501149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136029696914502461534415016165375 rfl
  have hInt84 : (-85025294304576841133208758501149 : Int) * 1099511627776 ≤ (-536209540112 : Int) * 174346580486788076585049128960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38316883572285615050634112794624 rfl
  have hBridge85 : (rup ((q11EdgeS003G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P05AtanValue.hi))) = N3.frac (-536209540112) 1099511627776 := root129_rup_cert (-536209540112 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G015082P05.g.lo = N3.frac (-536209540115) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-536209540115 : Int) * 1099511627776 = (-536209540115 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P05AtanValue.lo))) = q11EdgeS003G015082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G015082P05.g.hi = N3.frac (-33513096257) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-536209540112 : Int) * 68719476736 = (-33513096257 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P05AtanValue.hi))) = q11EdgeS003G015082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G015082P05.l.lo = N3.frac (459726081647) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (459726081647 : Int) * 1099511627776 = (459726081647 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P05LogValue.lo) = q11EdgeS003G015082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G015082P05.l.hi = N3.frac (28732880103) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (28732880103 : Int) * 68719476736 = (28732880103 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P05LogValue.hi) = q11EdgeS003G015082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G015082P05.a.lo = N3.frac (763553696363) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (763553696363 : Int) * 549755813888 = (763553696363 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G015082P05AtanValue.lo = q11EdgeS003G015082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G015082P05.a.hi = N3.frac (190888424091) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (190888424091 : Int) * 137438953472 = (190888424091 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G015082P05AtanValue.hi = q11EdgeS003G015082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G015082P05_exact : edge (q11EdgeS003G015082X - pinnedEdge 5) q11EdgeS003G015082Y = q11EdgeS003G015082P05 := by
  rw [q11EdgeS003G015082P05U_exact]
  exact q11EdgeS003G015082P05AtU_exact

end Li2Lean.P0.Q11Data
end
