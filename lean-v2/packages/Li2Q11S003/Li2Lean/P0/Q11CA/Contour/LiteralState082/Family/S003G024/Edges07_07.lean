/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G024.Coordinates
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
def q11EdgeS003G024082P07U : Rat := ((782588602260909809147 : Rat) / 639340023321118405625)
def q11EdgeS003G024082P07LogArgument : Rat := ((659445243075107633981238075997123964867609 : Rat) / 408755665420248226779138689181142031640625)
def q11EdgeS003G024082P07AtanArgument : Rat := ((782588602260909809147 : Rat) / 216795578106250000000)
theorem q11EdgeS003G024082P07U_exact : q11EdgeS003G024082X - pinnedEdge 7 = q11EdgeS003G024082P07U := by
  have hBridge1 : q11EdgeS003G024082X = N3.frac (12014769027977344123801) (5114720186568947245000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (639340023321118405625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12014769027977344123801 : Int) * 32 - (36 : Int) * 5114720186568947245000) * (639340023321118405625 : Int) = (782588602260909809147 : Int) * 5114720186568947245000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G024082X - pinnedEdge 7) = N3.frac (782588602260909809147) (639340023321118405625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G024082P07U = N3.frac (782588602260909809147) (639340023321118405625) := rfl
  have hInt9 : (639340023321118405625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (639340023321118405625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (782588602260909809147 : Int) * 639340023321118405625 = (782588602260909809147 : Int) * 639340023321118405625 := rfl
  have hBridge12 : (q11EdgeS003G024082X - pinnedEdge 7) = q11EdgeS003G024082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G024082P07LogArgument_exact : q11EdgeS003G024082P07U ^ 2 + q11EdgeS003G024082Y ^ 2 = q11EdgeS003G024082P07LogArgument := by
  have hBridge1 : q11EdgeS003G024082P07U = N3.frac (782588602260909809147) (639340023321118405625) := rfl
  have hInt2 : (639340023321118405625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (639340023321118405625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (408755665420248226779138689181142031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (782588602260909809147 : Int) * (782588602260909809147 : Int) * (408755665420248226779138689181142031640625 : Int) = (612444920388684489644949013497123964867609 : Int) * 639340023321118405625 * 639340023321118405625 := rfl
  have hBridge6 : (q11EdgeS003G024082P07U * q11EdgeS003G024082P07U) = N3.frac (612444920388684489644949013497123964867609) (408755665420248226779138689181142031640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P07U ^ 2) = (q11EdgeS003G024082P07U * q11EdgeS003G024082P07U) := pow_two q11EdgeS003G024082P07U
  have hBridge8 : (q11EdgeS003G024082P07U ^ 2) = N3.frac (612444920388684489644949013497123964867609) (408755665420248226779138689181142031640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
  have hInt10 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1046414503475835460554595044303723601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (346872924970000000 : Int) * (346872924970000000 : Int) * (1046414503475835460554595044303723601 : Int) = (120320826077243249500900000000000000 : Int) * 1022944037313789449 * 1022944037313789449 := rfl
  have hBridge14 : (q11EdgeS003G024082Y * q11EdgeS003G024082Y) = N3.frac (120320826077243249500900000000000000) (1046414503475835460554595044303723601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G024082Y ^ 2) = (q11EdgeS003G024082Y * q11EdgeS003G024082Y) := pow_two q11EdgeS003G024082Y
  have hBridge16 : (q11EdgeS003G024082Y ^ 2) = N3.frac (120320826077243249500900000000000000) (1046414503475835460554595044303723601) := hBridge15.trans hBridge14
  have hInt17 : (408755665420248226779138689181142031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1046414503475835460554595044303723601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (408755665420248226779138689181142031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((612444920388684489644949013497123964867609 : Int) * 1046414503475835460554595044303723601 + (120320826077243249500900000000000000 : Int) * 408755665420248226779138689181142031640625) * (408755665420248226779138689181142031640625 : Int) = (659445243075107633981238075997123964867609 : Int) * 408755665420248226779138689181142031640625 * 1046414503475835460554595044303723601 := rfl
  have hBridge21 : ((q11EdgeS003G024082P07U ^ 2) + (q11EdgeS003G024082Y ^ 2)) = N3.frac (659445243075107633981238075997123964867609) (408755665420248226779138689181142031640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G024082P07LogArgument = N3.frac (659445243075107633981238075997123964867609) (408755665420248226779138689181142031640625) := rfl
  have hInt23 : (408755665420248226779138689181142031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (408755665420248226779138689181142031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (659445243075107633981238075997123964867609 : Int) * 408755665420248226779138689181142031640625 = (659445243075107633981238075997123964867609 : Int) * 408755665420248226779138689181142031640625 := rfl
  have hBridge26 : ((q11EdgeS003G024082P07U ^ 2) + (q11EdgeS003G024082Y ^ 2)) = q11EdgeS003G024082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G024082P07AtanArgument_exact : q11EdgeS003G024082P07U / q11EdgeS003G024082Y = q11EdgeS003G024082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G024082P07U = N3.frac (782588602260909809147) (639340023321118405625) := rfl
  have hBridge2 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
  have hInt3 : (639340023321118405625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (216795578106250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (346872924970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (782588602260909809147 : Int) * 1022944037313789449 * (216795578106250000000 : Int) = (782588602260909809147 : Int) * 639340023321118405625 * (346872924970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G024082P07U / q11EdgeS003G024082Y) = N3.frac (782588602260909809147) (216795578106250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G024082P07AtanArgument = N3.frac (782588602260909809147) (216795578106250000000) := rfl
  have hInt10 : (216795578106250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (216795578106250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (782588602260909809147 : Int) * 216795578106250000000 = (782588602260909809147 : Int) * 216795578106250000000 := rfl
  have hBridge13 : (q11EdgeS003G024082P07U / q11EdgeS003G024082Y) = q11EdgeS003G024082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G024082P07LogK : Int := 1
def q11EdgeS003G024082P07LogDown : Rat := ((886920688789 : Rat) / 1099511627776)
def q11EdgeS003G024082P07LogUp : Rat := ((443460344395 : Rat) / 549755813888)
def q11EdgeS003G024082P07LogY : Rat := ((-212590938987 : Rat) / 1986432316565)
theorem q11EdgeS003G024082P07LogK_exact : logRed q11EdgeS003G024082P07LogArgument = q11EdgeS003G024082P07LogK := by
  have hBridge1 : q11EdgeS003G024082P07LogArgument = N3.frac (659445243075107633981238075997123964867609) (408755665420248226779138689181142031640625) := rfl
  have hInt2 : (408755665420248226779138689181142031640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (192775419600345443127031009920268960257414 : Int) * 659445243075107633981238075997123964867609 + (-311004456186696759419591985300966195491621 : Int) * 408755665420248226779138689181142031640625 = 1 := rfl
  have hBridge4 : q11EdgeS003G024082P07LogArgument.num = (659445243075107633981238075997123964867609 : Int) ∧ q11EdgeS003G024082P07LogArgument.den = (408755665420248226779138689181142031640625 : Nat) := N3.canonical hInt2 (192775419600345443127031009920268960257414) (-311004456186696759419591985300966195491621) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 659445243075107633981238075997123964867609 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (659445243075107633981238075997123964867609 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 659445243075107633981238075997123964867609 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 408755665420248226779138689181142031640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (408755665420248226779138689181142031640625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 408755665420248226779138689181142031640625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (408755665420248226779138689181142031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (408755665420248226779138689181142031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (659445243075107633981238075997123964867609 : Int) * 1 * (408755665420248226779138689181142031640625 : Int) = (659445243075107633981238075997123964867609 : Int) * 408755665420248226779138689181142031640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G024082P07LogArgument / pow2z (0 : Int)) = N3.frac (659445243075107633981238075997123964867609) (408755665420248226779138689181142031640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (408755665420248226779138689181142031640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408755665420248226779138689181142031640624 rfl
  have hInt41 : (4 : Int) * 408755665420248226779138689181142031640625 < (659445243075107633981238075997123964867609 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 343313067544329994827159471266803768040326 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G024082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G024082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G024082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 659445243075107633981238075997123964867609 : Int) - (Nat.log2 408755665420248226779138689181142031640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G024082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G024082P07LogDown_exact : rdn (q11EdgeS003G024082P07LogArgument / pow2z q11EdgeS003G024082P07LogK) = q11EdgeS003G024082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G024082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G024082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G024082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P07LogArgument = N3.frac (659445243075107633981238075997123964867609) (408755665420248226779138689181142031640625) := rfl
  have hInt10 : (408755665420248226779138689181142031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (817511330840496453558277378362284063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (659445243075107633981238075997123964867609 : Int) * 1 * (817511330840496453558277378362284063281250 : Int) = (659445243075107633981238075997123964867609 : Int) * 408755665420248226779138689181142031640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P07LogArgument / pow2z q11EdgeS003G024082P07LogK) = N3.frac (659445243075107633981238075997123964867609) (817511330840496453558277378362284063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (817511330840496453558277378362284063281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (886920688789 : Int) * 817511330840496453558277378362284063281250 ≤ (659445243075107633981238075997123964867609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 786413580495966013994018721359894498201334 rfl
  have hInt18 : (659445243075107633981238075997123964867609 : Int) * 1099511627776 < ((886920688789 : Int)+1) * 817511330840496453558277378362284063281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31097750344530439564258657002389565079915 rfl
  have hBridge19 : (rdn (q11EdgeS003G024082P07LogArgument / pow2z q11EdgeS003G024082P07LogK)) = N3.frac (886920688789) 1099511627776 := root129_rdn_cert (886920688789 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G024082P07LogDown = N3.frac (886920688789) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (886920688789 : Int) * 1099511627776 = (886920688789 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G024082P07LogArgument / pow2z q11EdgeS003G024082P07LogK)) = q11EdgeS003G024082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G024082P07LogUp_exact : rup (q11EdgeS003G024082P07LogArgument / pow2z q11EdgeS003G024082P07LogK) = q11EdgeS003G024082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G024082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G024082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G024082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P07LogArgument = N3.frac (659445243075107633981238075997123964867609) (408755665420248226779138689181142031640625) := rfl
  have hInt10 : (408755665420248226779138689181142031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (817511330840496453558277378362284063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (659445243075107633981238075997123964867609 : Int) * 1 * (817511330840496453558277378362284063281250 : Int) = (659445243075107633981238075997123964867609 : Int) * 408755665420248226779138689181142031640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P07LogArgument / pow2z q11EdgeS003G024082P07LogK) = N3.frac (659445243075107633981238075997123964867609) (817511330840496453558277378362284063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (817511330840496453558277378362284063281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((886920688790 : Int)-1) * 817511330840496453558277378362284063281250 < (659445243075107633981238075997123964867609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 786413580495966013994018721359894498201333 rfl
  have hInt18 : (659445243075107633981238075997123964867609 : Int) * 1099511627776 ≤ (886920688790 : Int) * 817511330840496453558277378362284063281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31097750344530439564258657002389565079916 rfl
  have hBridge19 : (rup (q11EdgeS003G024082P07LogArgument / pow2z q11EdgeS003G024082P07LogK)) = N3.frac (886920688790) 1099511627776 := root129_rup_cert (886920688790 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G024082P07LogUp = N3.frac (443460344395) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (886920688790 : Int) * 549755813888 = (443460344395 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G024082P07LogArgument / pow2z q11EdgeS003G024082P07LogK)) = q11EdgeS003G024082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G024082P07LogY_exact : logCoordinate q11EdgeS003G024082P07LogDown = q11EdgeS003G024082P07LogY := by
  have hBridge1 : q11EdgeS003G024082P07LogDown = N3.frac (886920688789) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((886920688789 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-212590938987 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G024082P07LogDown - (1 : Rat)) = N3.frac (-212590938987) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((886920688789 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1986432316565 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G024082P07LogDown + (1 : Rat)) = N3.frac (1986432316565) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-212590938987 : Int) * 1099511627776 * (1986432316565 : Int) = (-212590938987 : Int) * 1099511627776 * (1986432316565 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G024082P07LogDown - (1 : Rat)) / (q11EdgeS003G024082P07LogDown + (1 : Rat))) = N3.frac (-212590938987) (1986432316565) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G024082P07LogDown = ((q11EdgeS003G024082P07LogDown - (1 : Rat)) / (q11EdgeS003G024082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G024082P07LogDown = N3.frac (-212590938987) (1986432316565) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G024082P07LogY = N3.frac (-212590938987) (1986432316565) := rfl
  have hInt23 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-212590938987 : Int) * 1986432316565 = (-212590938987 : Int) * 1986432316565 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G024082P07LogDown = q11EdgeS003G024082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G024082P07LogH0 : Rat := ((10563230847463542497962923193110888305483346261078050220699324155143615894517929284337547743975714879106330960032576698481124 : Rat) / 10522777924565556756075793621574719695946362678636632094921873446542100012764972204221561835873663472711259483946868544921875)
def q11EdgeS003G024082P07LogH1 : Rat := ((2685231054522551938155278450336818471397088648716114192668890517150683915862910081764858831192013963 : Rat) / 8000260266066606695502163166831520874647095655550613625229164099215515141172296706859395642262890625)
def q11EdgeS003G024082P07LogH2 : Rat := ((136281081122693711620935667016190967221957799456092671733663395545255607584 : Rat) / 675826655741262748742288862683873325710705728550280977717012614016254671875)
def q11EdgeS003G024082P07LogH3 : Rat := ((172812608341908200880522755623771572837146832901127 : Rat) / 1198907875722720825166082892112117523002354756248125)
def q11EdgeS003G024082P07LogH4 : Rat := ((43811800997286085316666996 : Rat) / 390645421481085444966523275)
def q11EdgeS003G024082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G024082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G024082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G024082P07LogP1 : Rat := ((45194907339374356586169 : Rat) / 3945913348293792373399225)
def q11EdgeS003G024082P07LogP2 : Rat := ((2042579649414634083368444790842190107922096561 : Rat) / 15570232152243127599559518079378149649381230600625)
def q11EdgeS003G024082P07LogP3 : Rat := ((92314197988586146132961198593290141231479997428222578929777135064809 : Rat) / 61438786885569340794753532971261211428245975322752816156092055819659515625)
def q11EdgeS003G024082P07LogP4 : Rat := ((4172131624202809482112230820199428595171284375941618479631529711436567032596106121808026721 : Rat) / 242432129274745657439459489903985481049911989562139806825126184824712580035524142632102898250390625)
def q11EdgeS003G024082P07LogP5 : Rat := ((188559102163519409239417138891315382460683945140952689597433636060084559138231895698440023635193500384255891021849 : Rat) / 956616174960505159643253965597701790540578425330602917720170313322009092069542927656505621443060315701023589449715322265625)
def q11EdgeS003G024082P07LogP6 : Rat := ((8521911150275882468480504886614731739042658859310214321102676318331404661656042249309767440085877472348372601444935004528077688630206481 : Rat) / 3774724533970407218732921825584847381770755780957855351618809330741000434716431940121469468212242112399027790125042298337202060263440304609619140625)
theorem q11EdgeS003G024082P07LogH6_exact : hsum (q11EdgeS003G024082P07LogY ^ 2) 6 0 = q11EdgeS003G024082P07LogH6 := by
  have hBridge1 : q11EdgeS003G024082P07LogY = N3.frac (-212590938987) (1986432316565) := rfl
  have hInt2 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-212590938987 : Int) * (-212590938987 : Int) * (3945913348293792373399225 : Int) = (45194907339374356586169 : Int) * 1986432316565 * 1986432316565 := rfl
  have hBridge6 : (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogY) = N3.frac (45194907339374356586169) (3945913348293792373399225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P07LogY ^ 2) = (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogY) := pow_two q11EdgeS003G024082P07LogY
  have hBridge8 : (q11EdgeS003G024082P07LogY ^ 2) = N3.frac (45194907339374356586169) (3945913348293792373399225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G024082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G024082P07LogH5_exact : hsum (q11EdgeS003G024082P07LogY ^ 2) 5 1 = q11EdgeS003G024082P07LogH5 := by
  have hBridge1 : q11EdgeS003G024082P07LogY = N3.frac (-212590938987) (1986432316565) := rfl
  have hInt2 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-212590938987 : Int) * (-212590938987 : Int) * (3945913348293792373399225 : Int) = (45194907339374356586169 : Int) * 1986432316565 * 1986432316565 := rfl
  have hBridge6 : (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogY) = N3.frac (45194907339374356586169) (3945913348293792373399225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P07LogY ^ 2) = (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogY) := pow_two q11EdgeS003G024082P07LogY
  have hBridge8 : (q11EdgeS003G024082P07LogY ^ 2) = N3.frac (45194907339374356586169) (3945913348293792373399225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (45194907339374356586169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3945913348293792373399225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G024082P07LogY ^ 2) * q11EdgeS003G024082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G024082P07LogY ^ 2) * q11EdgeS003G024082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G024082P07LogY ^ 2) * q11EdgeS003G024082P07LogH6)) = q11EdgeS003G024082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P07LogY ^ 2) 5 0 q11EdgeS003G024082P07LogH6 q11EdgeS003G024082P07LogH5 q11EdgeS003G024082P07LogH6_exact hBridge32
theorem q11EdgeS003G024082P07LogH4_exact : hsum (q11EdgeS003G024082P07LogY ^ 2) 4 2 = q11EdgeS003G024082P07LogH4 := by
  have hBridge1 : q11EdgeS003G024082P07LogY = N3.frac (-212590938987) (1986432316565) := rfl
  have hInt2 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-212590938987 : Int) * (-212590938987 : Int) * (3945913348293792373399225 : Int) = (45194907339374356586169 : Int) * 1986432316565 * 1986432316565 := rfl
  have hBridge6 : (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogY) = N3.frac (45194907339374356586169) (3945913348293792373399225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P07LogY ^ 2) = (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogY) := pow_two q11EdgeS003G024082P07LogY
  have hBridge8 : (q11EdgeS003G024082P07LogY ^ 2) = N3.frac (45194907339374356586169) (3945913348293792373399225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P07LogH4 = N3.frac (43811800997286085316666996) (390645421481085444966523275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43405046831231716107391475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (45194907339374356586169 : Int) * (1 : Int) * (43405046831231716107391475 : Int) = (45194907339374356586169 : Int) * 3945913348293792373399225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G024082P07LogY ^ 2) * q11EdgeS003G024082P07LogH5) = N3.frac (45194907339374356586169) (43405046831231716107391475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43405046831231716107391475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (390645421481085444966523275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43405046831231716107391475 + (45194907339374356586169 : Int) * 9) * (390645421481085444966523275 : Int) = (43811800997286085316666996 : Int) * 9 * 43405046831231716107391475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G024082P07LogY ^ 2) * q11EdgeS003G024082P07LogH5)) = N3.frac (43811800997286085316666996) (390645421481085444966523275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (390645421481085444966523275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (390645421481085444966523275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43811800997286085316666996 : Int) * 390645421481085444966523275 = (43811800997286085316666996 : Int) * 390645421481085444966523275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G024082P07LogY ^ 2) * q11EdgeS003G024082P07LogH5)) = q11EdgeS003G024082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P07LogY ^ 2) 4 1 q11EdgeS003G024082P07LogH5 q11EdgeS003G024082P07LogH4 q11EdgeS003G024082P07LogH5_exact hBridge32
theorem q11EdgeS003G024082P07LogH3_exact : hsum (q11EdgeS003G024082P07LogY ^ 2) 3 3 = q11EdgeS003G024082P07LogH3 := by
  have hBridge1 : q11EdgeS003G024082P07LogY = N3.frac (-212590938987) (1986432316565) := rfl
  have hInt2 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-212590938987 : Int) * (-212590938987 : Int) * (3945913348293792373399225 : Int) = (45194907339374356586169 : Int) * 1986432316565 * 1986432316565 := rfl
  have hBridge6 : (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogY) = N3.frac (45194907339374356586169) (3945913348293792373399225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P07LogY ^ 2) = (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogY) := pow_two q11EdgeS003G024082P07LogY
  have hBridge8 : (q11EdgeS003G024082P07LogY ^ 2) = N3.frac (45194907339374356586169) (3945913348293792373399225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P07LogH3 = N3.frac (172812608341908200880522755623771572837146832901127) (1198907875722720825166082892112117523002354756248125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P07LogH4 = N3.frac (43811800997286085316666996) (390645421481085444966523275) := rfl
  have hInt19 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (390645421481085444966523275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (171272553674674403595154698873159646143193536606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (45194907339374356586169 : Int) * (43811800997286085316666996 : Int) * (171272553674674403595154698873159646143193536606875 : Int) = (220007809604828183624008107230275241993328042036 : Int) * 3945913348293792373399225 * 390645421481085444966523275 := rfl
  have hBridge23 : ((q11EdgeS003G024082P07LogY ^ 2) * q11EdgeS003G024082P07LogH4) = N3.frac (220007809604828183624008107230275241993328042036) (171272553674674403595154698873159646143193536606875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (171272553674674403595154698873159646143193536606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1198907875722720825166082892112117523002354756248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 171272553674674403595154698873159646143193536606875 + (220007809604828183624008107230275241993328042036 : Int) * 7) * (1198907875722720825166082892112117523002354756248125 : Int) = (172812608341908200880522755623771572837146832901127 : Int) * 7 * 171272553674674403595154698873159646143193536606875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G024082P07LogY ^ 2) * q11EdgeS003G024082P07LogH4)) = N3.frac (172812608341908200880522755623771572837146832901127) (1198907875722720825166082892112117523002354756248125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1198907875722720825166082892112117523002354756248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1198907875722720825166082892112117523002354756248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (172812608341908200880522755623771572837146832901127 : Int) * 1198907875722720825166082892112117523002354756248125 = (172812608341908200880522755623771572837146832901127 : Int) * 1198907875722720825166082892112117523002354756248125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G024082P07LogY ^ 2) * q11EdgeS003G024082P07LogH4)) = q11EdgeS003G024082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P07LogY ^ 2) 3 2 q11EdgeS003G024082P07LogH4 q11EdgeS003G024082P07LogH3 q11EdgeS003G024082P07LogH4_exact hBridge32
theorem q11EdgeS003G024082P07LogH2_exact : hsum (q11EdgeS003G024082P07LogY ^ 2) 2 4 = q11EdgeS003G024082P07LogH2 := by
  have hBridge1 : q11EdgeS003G024082P07LogY = N3.frac (-212590938987) (1986432316565) := rfl
  have hInt2 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-212590938987 : Int) * (-212590938987 : Int) * (3945913348293792373399225 : Int) = (45194907339374356586169 : Int) * 1986432316565 * 1986432316565 := rfl
  have hBridge6 : (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogY) = N3.frac (45194907339374356586169) (3945913348293792373399225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P07LogY ^ 2) = (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogY) := pow_two q11EdgeS003G024082P07LogY
  have hBridge8 : (q11EdgeS003G024082P07LogY ^ 2) = N3.frac (45194907339374356586169) (3945913348293792373399225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P07LogH2 = N3.frac (136281081122693711620935667016190967221957799456092671733663395545255607584) (675826655741262748742288862683873325710705728550280977717012614016254671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P07LogH3 = N3.frac (172812608341908200880522755623771572837146832901127) (1198907875722720825166082892112117523002354756248125) := rfl
  have hInt19 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1198907875722720825166082892112117523002354756248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (675826655741262748742288862683873325710705728550280977717012614016254671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (45194907339374356586169 : Int) * (172812608341908200880522755623771572837146832901127 : Int) * (675826655741262748742288862683873325710705728550280977717012614016254671875 : Int) = (1115749974441161872477894479416302079816653746036476190260872742004673209 : Int) * 3945913348293792373399225 * 1198907875722720825166082892112117523002354756248125 := rfl
  have hBridge23 : ((q11EdgeS003G024082P07LogY ^ 2) * q11EdgeS003G024082P07LogH3) = N3.frac (1115749974441161872477894479416302079816653746036476190260872742004673209) (675826655741262748742288862683873325710705728550280977717012614016254671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (675826655741262748742288862683873325710705728550280977717012614016254671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (675826655741262748742288862683873325710705728550280977717012614016254671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 675826655741262748742288862683873325710705728550280977717012614016254671875 + (1115749974441161872477894479416302079816653746036476190260872742004673209 : Int) * 5) * (675826655741262748742288862683873325710705728550280977717012614016254671875 : Int) = (136281081122693711620935667016190967221957799456092671733663395545255607584 : Int) * 5 * 675826655741262748742288862683873325710705728550280977717012614016254671875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G024082P07LogY ^ 2) * q11EdgeS003G024082P07LogH3)) = N3.frac (136281081122693711620935667016190967221957799456092671733663395545255607584) (675826655741262748742288862683873325710705728550280977717012614016254671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (675826655741262748742288862683873325710705728550280977717012614016254671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (675826655741262748742288862683873325710705728550280977717012614016254671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136281081122693711620935667016190967221957799456092671733663395545255607584 : Int) * 675826655741262748742288862683873325710705728550280977717012614016254671875 = (136281081122693711620935667016190967221957799456092671733663395545255607584 : Int) * 675826655741262748742288862683873325710705728550280977717012614016254671875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G024082P07LogY ^ 2) * q11EdgeS003G024082P07LogH3)) = q11EdgeS003G024082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P07LogY ^ 2) 2 3 q11EdgeS003G024082P07LogH3 q11EdgeS003G024082P07LogH2 q11EdgeS003G024082P07LogH3_exact hBridge32
theorem q11EdgeS003G024082P07LogH1_exact : hsum (q11EdgeS003G024082P07LogY ^ 2) 1 5 = q11EdgeS003G024082P07LogH1 := by
  have hBridge1 : q11EdgeS003G024082P07LogY = N3.frac (-212590938987) (1986432316565) := rfl
  have hInt2 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-212590938987 : Int) * (-212590938987 : Int) * (3945913348293792373399225 : Int) = (45194907339374356586169 : Int) * 1986432316565 * 1986432316565 := rfl
  have hBridge6 : (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogY) = N3.frac (45194907339374356586169) (3945913348293792373399225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P07LogY ^ 2) = (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogY) := pow_two q11EdgeS003G024082P07LogY
  have hBridge8 : (q11EdgeS003G024082P07LogY ^ 2) = N3.frac (45194907339374356586169) (3945913348293792373399225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P07LogH1 = N3.frac (2685231054522551938155278450336818471397088648716114192668890517150683915862910081764858831192013963) (8000260266066606695502163166831520874647095655550613625229164099215515141172296706859395642262890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P07LogH2 = N3.frac (136281081122693711620935667016190967221957799456092671733663395545255607584) (675826655741262748742288862683873325710705728550280977717012614016254671875) := rfl
  have hInt19 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (675826655741262748742288862683873325710705728550280977717012614016254671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2666753422022202231834054388943840291549031885183537875076388033071838380390765568953131880754296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (45194907339374356586169 : Int) * (136281081122693711620935667016190967221957799456092671733663395545255607584 : Int) * (2666753422022202231834054388943840291549031885183537875076388033071838380390765568953131880754296875 : Int) = (6159210833449902107074687130992726616018921177525439197500828026281845157381504270575650145905696 : Int) * 3945913348293792373399225 * 675826655741262748742288862683873325710705728550280977717012614016254671875 := rfl
  have hBridge23 : ((q11EdgeS003G024082P07LogY ^ 2) * q11EdgeS003G024082P07LogH2) = N3.frac (6159210833449902107074687130992726616018921177525439197500828026281845157381504270575650145905696) (2666753422022202231834054388943840291549031885183537875076388033071838380390765568953131880754296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2666753422022202231834054388943840291549031885183537875076388033071838380390765568953131880754296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8000260266066606695502163166831520874647095655550613625229164099215515141172296706859395642262890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2666753422022202231834054388943840291549031885183537875076388033071838380390765568953131880754296875 + (6159210833449902107074687130992726616018921177525439197500828026281845157381504270575650145905696 : Int) * 3) * (8000260266066606695502163166831520874647095655550613625229164099215515141172296706859395642262890625 : Int) = (2685231054522551938155278450336818471397088648716114192668890517150683915862910081764858831192013963 : Int) * 3 * 2666753422022202231834054388943840291549031885183537875076388033071838380390765568953131880754296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G024082P07LogY ^ 2) * q11EdgeS003G024082P07LogH2)) = N3.frac (2685231054522551938155278450336818471397088648716114192668890517150683915862910081764858831192013963) (8000260266066606695502163166831520874647095655550613625229164099215515141172296706859395642262890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8000260266066606695502163166831520874647095655550613625229164099215515141172296706859395642262890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8000260266066606695502163166831520874647095655550613625229164099215515141172296706859395642262890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2685231054522551938155278450336818471397088648716114192668890517150683915862910081764858831192013963 : Int) * 8000260266066606695502163166831520874647095655550613625229164099215515141172296706859395642262890625 = (2685231054522551938155278450336818471397088648716114192668890517150683915862910081764858831192013963 : Int) * 8000260266066606695502163166831520874647095655550613625229164099215515141172296706859395642262890625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G024082P07LogY ^ 2) * q11EdgeS003G024082P07LogH2)) = q11EdgeS003G024082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P07LogY ^ 2) 1 4 q11EdgeS003G024082P07LogH2 q11EdgeS003G024082P07LogH1 q11EdgeS003G024082P07LogH2_exact hBridge32
theorem q11EdgeS003G024082P07LogH0_exact : hsum (q11EdgeS003G024082P07LogY ^ 2) 0 6 = q11EdgeS003G024082P07LogH0 := by
  have hBridge1 : q11EdgeS003G024082P07LogY = N3.frac (-212590938987) (1986432316565) := rfl
  have hInt2 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-212590938987 : Int) * (-212590938987 : Int) * (3945913348293792373399225 : Int) = (45194907339374356586169 : Int) * 1986432316565 * 1986432316565 := rfl
  have hBridge6 : (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogY) = N3.frac (45194907339374356586169) (3945913348293792373399225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P07LogY ^ 2) = (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogY) := pow_two q11EdgeS003G024082P07LogY
  have hBridge8 : (q11EdgeS003G024082P07LogY ^ 2) = N3.frac (45194907339374356586169) (3945913348293792373399225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P07LogH0 = N3.frac (10563230847463542497962923193110888305483346261078050220699324155143615894517929284337547743975714879106330960032576698481124) (10522777924565556756075793621574719695946362678636632094921873446542100012764972204221561835873663472711259483946868544921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P07LogH1 = N3.frac (2685231054522551938155278450336818471397088648716114192668890517150683915862910081764858831192013963) (8000260266066606695502163166831520874647095655550613625229164099215515141172296706859395642262890625) := rfl
  have hInt19 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8000260266066606695502163166831520874647095655550613625229164099215515141172296706859395642262890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10522777924565556756075793621574719695946362678636632094921873446542100012764972204221561835873663472711259483946868544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (45194907339374356586169 : Int) * (2685231054522551938155278450336818471397088648716114192668890517150683915862910081764858831192013963 : Int) * (10522777924565556756075793621574719695946362678636632094921873446542100012764972204221561835873663472711259483946868544921875 : Int) = (40452922897985741887129571536168609536983582441418125777450708601515881752957080115985908102051406395071476085708153559249 : Int) * 3945913348293792373399225 * 8000260266066606695502163166831520874647095655550613625229164099215515141172296706859395642262890625 := rfl
  have hBridge23 : ((q11EdgeS003G024082P07LogY ^ 2) * q11EdgeS003G024082P07LogH1) = N3.frac (40452922897985741887129571536168609536983582441418125777450708601515881752957080115985908102051406395071476085708153559249) (10522777924565556756075793621574719695946362678636632094921873446542100012764972204221561835873663472711259483946868544921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10522777924565556756075793621574719695946362678636632094921873446542100012764972204221561835873663472711259483946868544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10522777924565556756075793621574719695946362678636632094921873446542100012764972204221561835873663472711259483946868544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10522777924565556756075793621574719695946362678636632094921873446542100012764972204221561835873663472711259483946868544921875 + (40452922897985741887129571536168609536983582441418125777450708601515881752957080115985908102051406395071476085708153559249 : Int) * 1) * (10522777924565556756075793621574719695946362678636632094921873446542100012764972204221561835873663472711259483946868544921875 : Int) = (10563230847463542497962923193110888305483346261078050220699324155143615894517929284337547743975714879106330960032576698481124 : Int) * 1 * 10522777924565556756075793621574719695946362678636632094921873446542100012764972204221561835873663472711259483946868544921875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G024082P07LogY ^ 2) * q11EdgeS003G024082P07LogH1)) = N3.frac (10563230847463542497962923193110888305483346261078050220699324155143615894517929284337547743975714879106330960032576698481124) (10522777924565556756075793621574719695946362678636632094921873446542100012764972204221561835873663472711259483946868544921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10522777924565556756075793621574719695946362678636632094921873446542100012764972204221561835873663472711259483946868544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10522777924565556756075793621574719695946362678636632094921873446542100012764972204221561835873663472711259483946868544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10563230847463542497962923193110888305483346261078050220699324155143615894517929284337547743975714879106330960032576698481124 : Int) * 10522777924565556756075793621574719695946362678636632094921873446542100012764972204221561835873663472711259483946868544921875 = (10563230847463542497962923193110888305483346261078050220699324155143615894517929284337547743975714879106330960032576698481124 : Int) * 10522777924565556756075793621574719695946362678636632094921873446542100012764972204221561835873663472711259483946868544921875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G024082P07LogY ^ 2) * q11EdgeS003G024082P07LogH1)) = q11EdgeS003G024082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P07LogY ^ 2) 0 5 q11EdgeS003G024082P07LogH1 q11EdgeS003G024082P07LogH0 q11EdgeS003G024082P07LogH1_exact hBridge32
theorem q11EdgeS003G024082P07LogP0_exact : (q11EdgeS003G024082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G024082P07LogP0 := by
  have hBridge1 : q11EdgeS003G024082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G024082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G024082P07LogP1_exact : (q11EdgeS003G024082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G024082P07LogP1 := by
  have hBridge1 : q11EdgeS003G024082P07LogP1 = N3.frac (45194907339374356586169) (3945913348293792373399225) := rfl
  have hBridge2 : q11EdgeS003G024082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G024082P07LogY = N3.frac (-212590938987) (1986432316565) := rfl
  have hInt4 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-212590938987 : Int) * (-212590938987 : Int) * (3945913348293792373399225 : Int) = (45194907339374356586169 : Int) * 1986432316565 * 1986432316565 := rfl
  have hBridge8 : (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogY) = N3.frac (45194907339374356586169) (3945913348293792373399225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P07LogY ^ 2) = (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogY) := pow_two q11EdgeS003G024082P07LogY
  have hBridge10 : (q11EdgeS003G024082P07LogY ^ 2) = N3.frac (45194907339374356586169) (3945913348293792373399225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (45194907339374356586169 : Int) * (3945913348293792373399225 : Int) = (45194907339374356586169 : Int) * 1 * 3945913348293792373399225 := rfl
  have hBridge15 : (q11EdgeS003G024082P07LogP0 * (q11EdgeS003G024082P07LogY ^ 2)) = N3.frac (45194907339374356586169) (3945913348293792373399225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45194907339374356586169 : Int) * 3945913348293792373399225 = (45194907339374356586169 : Int) * 3945913348293792373399225 := rfl
  have hBridge19 : (q11EdgeS003G024082P07LogP0 * (q11EdgeS003G024082P07LogY ^ 2)) = q11EdgeS003G024082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P07LogY ^ 2) 0 q11EdgeS003G024082P07LogP0 q11EdgeS003G024082P07LogP1 q11EdgeS003G024082P07LogP0_exact hBridge19
theorem q11EdgeS003G024082P07LogP2_exact : (q11EdgeS003G024082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G024082P07LogP2 := by
  have hBridge1 : q11EdgeS003G024082P07LogP2 = N3.frac (2042579649414634083368444790842190107922096561) (15570232152243127599559518079378149649381230600625) := rfl
  have hBridge2 : q11EdgeS003G024082P07LogP1 = N3.frac (45194907339374356586169) (3945913348293792373399225) := rfl
  have hBridge3 : q11EdgeS003G024082P07LogY = N3.frac (-212590938987) (1986432316565) := rfl
  have hInt4 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-212590938987 : Int) * (-212590938987 : Int) * (3945913348293792373399225 : Int) = (45194907339374356586169 : Int) * 1986432316565 * 1986432316565 := rfl
  have hBridge8 : (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogY) = N3.frac (45194907339374356586169) (3945913348293792373399225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P07LogY ^ 2) = (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogY) := pow_two q11EdgeS003G024082P07LogY
  have hBridge10 : (q11EdgeS003G024082P07LogY ^ 2) = N3.frac (45194907339374356586169) (3945913348293792373399225) := hBridge9.trans hBridge8
  have hInt11 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15570232152243127599559518079378149649381230600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45194907339374356586169 : Int) * (45194907339374356586169 : Int) * (15570232152243127599559518079378149649381230600625 : Int) = (2042579649414634083368444790842190107922096561 : Int) * 3945913348293792373399225 * 3945913348293792373399225 := rfl
  have hBridge15 : (q11EdgeS003G024082P07LogP1 * (q11EdgeS003G024082P07LogY ^ 2)) = N3.frac (2042579649414634083368444790842190107922096561) (15570232152243127599559518079378149649381230600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15570232152243127599559518079378149649381230600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15570232152243127599559518079378149649381230600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2042579649414634083368444790842190107922096561 : Int) * 15570232152243127599559518079378149649381230600625 = (2042579649414634083368444790842190107922096561 : Int) * 15570232152243127599559518079378149649381230600625 := rfl
  have hBridge19 : (q11EdgeS003G024082P07LogP1 * (q11EdgeS003G024082P07LogY ^ 2)) = q11EdgeS003G024082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P07LogY ^ 2) 1 q11EdgeS003G024082P07LogP1 q11EdgeS003G024082P07LogP2 q11EdgeS003G024082P07LogP1_exact hBridge19
theorem q11EdgeS003G024082P07LogP3_exact : (q11EdgeS003G024082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G024082P07LogP3 := by
  have hBridge1 : q11EdgeS003G024082P07LogP3 = N3.frac (92314197988586146132961198593290141231479997428222578929777135064809) (61438786885569340794753532971261211428245975322752816156092055819659515625) := rfl
  have hBridge2 : q11EdgeS003G024082P07LogP2 = N3.frac (2042579649414634083368444790842190107922096561) (15570232152243127599559518079378149649381230600625) := rfl
  have hBridge3 : q11EdgeS003G024082P07LogY = N3.frac (-212590938987) (1986432316565) := rfl
  have hInt4 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-212590938987 : Int) * (-212590938987 : Int) * (3945913348293792373399225 : Int) = (45194907339374356586169 : Int) * 1986432316565 * 1986432316565 := rfl
  have hBridge8 : (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogY) = N3.frac (45194907339374356586169) (3945913348293792373399225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P07LogY ^ 2) = (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogY) := pow_two q11EdgeS003G024082P07LogY
  have hBridge10 : (q11EdgeS003G024082P07LogY ^ 2) = N3.frac (45194907339374356586169) (3945913348293792373399225) := hBridge9.trans hBridge8
  have hInt11 : (15570232152243127599559518079378149649381230600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (61438786885569340794753532971261211428245975322752816156092055819659515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2042579649414634083368444790842190107922096561 : Int) * (45194907339374356586169 : Int) * (61438786885569340794753532971261211428245975322752816156092055819659515625 : Int) = (92314197988586146132961198593290141231479997428222578929777135064809 : Int) * 15570232152243127599559518079378149649381230600625 * 3945913348293792373399225 := rfl
  have hBridge15 : (q11EdgeS003G024082P07LogP2 * (q11EdgeS003G024082P07LogY ^ 2)) = N3.frac (92314197988586146132961198593290141231479997428222578929777135064809) (61438786885569340794753532971261211428245975322752816156092055819659515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (61438786885569340794753532971261211428245975322752816156092055819659515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (61438786885569340794753532971261211428245975322752816156092055819659515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92314197988586146132961198593290141231479997428222578929777135064809 : Int) * 61438786885569340794753532971261211428245975322752816156092055819659515625 = (92314197988586146132961198593290141231479997428222578929777135064809 : Int) * 61438786885569340794753532971261211428245975322752816156092055819659515625 := rfl
  have hBridge19 : (q11EdgeS003G024082P07LogP2 * (q11EdgeS003G024082P07LogY ^ 2)) = q11EdgeS003G024082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P07LogY ^ 2) 2 q11EdgeS003G024082P07LogP2 q11EdgeS003G024082P07LogP3 q11EdgeS003G024082P07LogP2_exact hBridge19
theorem q11EdgeS003G024082P07LogP4_exact : (q11EdgeS003G024082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G024082P07LogP4 := by
  have hBridge1 : q11EdgeS003G024082P07LogP4 = N3.frac (4172131624202809482112230820199428595171284375941618479631529711436567032596106121808026721) (242432129274745657439459489903985481049911989562139806825126184824712580035524142632102898250390625) := rfl
  have hBridge2 : q11EdgeS003G024082P07LogP3 = N3.frac (92314197988586146132961198593290141231479997428222578929777135064809) (61438786885569340794753532971261211428245975322752816156092055819659515625) := rfl
  have hBridge3 : q11EdgeS003G024082P07LogY = N3.frac (-212590938987) (1986432316565) := rfl
  have hInt4 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-212590938987 : Int) * (-212590938987 : Int) * (3945913348293792373399225 : Int) = (45194907339374356586169 : Int) * 1986432316565 * 1986432316565 := rfl
  have hBridge8 : (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogY) = N3.frac (45194907339374356586169) (3945913348293792373399225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P07LogY ^ 2) = (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogY) := pow_two q11EdgeS003G024082P07LogY
  have hBridge10 : (q11EdgeS003G024082P07LogY ^ 2) = N3.frac (45194907339374356586169) (3945913348293792373399225) := hBridge9.trans hBridge8
  have hInt11 : (61438786885569340794753532971261211428245975322752816156092055819659515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (242432129274745657439459489903985481049911989562139806825126184824712580035524142632102898250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92314197988586146132961198593290141231479997428222578929777135064809 : Int) * (45194907339374356586169 : Int) * (242432129274745657439459489903985481049911989562139806825126184824712580035524142632102898250390625 : Int) = (4172131624202809482112230820199428595171284375941618479631529711436567032596106121808026721 : Int) * 61438786885569340794753532971261211428245975322752816156092055819659515625 * 3945913348293792373399225 := rfl
  have hBridge15 : (q11EdgeS003G024082P07LogP3 * (q11EdgeS003G024082P07LogY ^ 2)) = N3.frac (4172131624202809482112230820199428595171284375941618479631529711436567032596106121808026721) (242432129274745657439459489903985481049911989562139806825126184824712580035524142632102898250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (242432129274745657439459489903985481049911989562139806825126184824712580035524142632102898250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (242432129274745657439459489903985481049911989562139806825126184824712580035524142632102898250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4172131624202809482112230820199428595171284375941618479631529711436567032596106121808026721 : Int) * 242432129274745657439459489903985481049911989562139806825126184824712580035524142632102898250390625 = (4172131624202809482112230820199428595171284375941618479631529711436567032596106121808026721 : Int) * 242432129274745657439459489903985481049911989562139806825126184824712580035524142632102898250390625 := rfl
  have hBridge19 : (q11EdgeS003G024082P07LogP3 * (q11EdgeS003G024082P07LogY ^ 2)) = q11EdgeS003G024082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P07LogY ^ 2) 3 q11EdgeS003G024082P07LogP3 q11EdgeS003G024082P07LogP4 q11EdgeS003G024082P07LogP3_exact hBridge19
theorem q11EdgeS003G024082P07LogP5_exact : (q11EdgeS003G024082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G024082P07LogP5 := by
  have hBridge1 : q11EdgeS003G024082P07LogP5 = N3.frac (188559102163519409239417138891315382460683945140952689597433636060084559138231895698440023635193500384255891021849) (956616174960505159643253965597701790540578425330602917720170313322009092069542927656505621443060315701023589449715322265625) := rfl
  have hBridge2 : q11EdgeS003G024082P07LogP4 = N3.frac (4172131624202809482112230820199428595171284375941618479631529711436567032596106121808026721) (242432129274745657439459489903985481049911989562139806825126184824712580035524142632102898250390625) := rfl
  have hBridge3 : q11EdgeS003G024082P07LogY = N3.frac (-212590938987) (1986432316565) := rfl
  have hInt4 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-212590938987 : Int) * (-212590938987 : Int) * (3945913348293792373399225 : Int) = (45194907339374356586169 : Int) * 1986432316565 * 1986432316565 := rfl
  have hBridge8 : (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogY) = N3.frac (45194907339374356586169) (3945913348293792373399225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P07LogY ^ 2) = (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogY) := pow_two q11EdgeS003G024082P07LogY
  have hBridge10 : (q11EdgeS003G024082P07LogY ^ 2) = N3.frac (45194907339374356586169) (3945913348293792373399225) := hBridge9.trans hBridge8
  have hInt11 : (242432129274745657439459489903985481049911989562139806825126184824712580035524142632102898250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (956616174960505159643253965597701790540578425330602917720170313322009092069542927656505621443060315701023589449715322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4172131624202809482112230820199428595171284375941618479631529711436567032596106121808026721 : Int) * (45194907339374356586169 : Int) * (956616174960505159643253965597701790540578425330602917720170313322009092069542927656505621443060315701023589449715322265625 : Int) = (188559102163519409239417138891315382460683945140952689597433636060084559138231895698440023635193500384255891021849 : Int) * 242432129274745657439459489903985481049911989562139806825126184824712580035524142632102898250390625 * 3945913348293792373399225 := rfl
  have hBridge15 : (q11EdgeS003G024082P07LogP4 * (q11EdgeS003G024082P07LogY ^ 2)) = N3.frac (188559102163519409239417138891315382460683945140952689597433636060084559138231895698440023635193500384255891021849) (956616174960505159643253965597701790540578425330602917720170313322009092069542927656505621443060315701023589449715322265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (956616174960505159643253965597701790540578425330602917720170313322009092069542927656505621443060315701023589449715322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (956616174960505159643253965597701790540578425330602917720170313322009092069542927656505621443060315701023589449715322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (188559102163519409239417138891315382460683945140952689597433636060084559138231895698440023635193500384255891021849 : Int) * 956616174960505159643253965597701790540578425330602917720170313322009092069542927656505621443060315701023589449715322265625 = (188559102163519409239417138891315382460683945140952689597433636060084559138231895698440023635193500384255891021849 : Int) * 956616174960505159643253965597701790540578425330602917720170313322009092069542927656505621443060315701023589449715322265625 := rfl
  have hBridge19 : (q11EdgeS003G024082P07LogP4 * (q11EdgeS003G024082P07LogY ^ 2)) = q11EdgeS003G024082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P07LogY ^ 2) 4 q11EdgeS003G024082P07LogP4 q11EdgeS003G024082P07LogP5 q11EdgeS003G024082P07LogP4_exact hBridge19
theorem q11EdgeS003G024082P07LogP6_exact : (q11EdgeS003G024082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G024082P07LogP6 := by
  have hBridge1 : q11EdgeS003G024082P07LogP6 = N3.frac (8521911150275882468480504886614731739042658859310214321102676318331404661656042249309767440085877472348372601444935004528077688630206481) (3774724533970407218732921825584847381770755780957855351618809330741000434716431940121469468212242112399027790125042298337202060263440304609619140625) := rfl
  have hBridge2 : q11EdgeS003G024082P07LogP5 = N3.frac (188559102163519409239417138891315382460683945140952689597433636060084559138231895698440023635193500384255891021849) (956616174960505159643253965597701790540578425330602917720170313322009092069542927656505621443060315701023589449715322265625) := rfl
  have hBridge3 : q11EdgeS003G024082P07LogY = N3.frac (-212590938987) (1986432316565) := rfl
  have hInt4 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-212590938987 : Int) * (-212590938987 : Int) * (3945913348293792373399225 : Int) = (45194907339374356586169 : Int) * 1986432316565 * 1986432316565 := rfl
  have hBridge8 : (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogY) = N3.frac (45194907339374356586169) (3945913348293792373399225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P07LogY ^ 2) = (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogY) := pow_two q11EdgeS003G024082P07LogY
  have hBridge10 : (q11EdgeS003G024082P07LogY ^ 2) = N3.frac (45194907339374356586169) (3945913348293792373399225) := hBridge9.trans hBridge8
  have hInt11 : (956616174960505159643253965597701790540578425330602917720170313322009092069542927656505621443060315701023589449715322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3774724533970407218732921825584847381770755780957855351618809330741000434716431940121469468212242112399027790125042298337202060263440304609619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (188559102163519409239417138891315382460683945140952689597433636060084559138231895698440023635193500384255891021849 : Int) * (45194907339374356586169 : Int) * (3774724533970407218732921825584847381770755780957855351618809330741000434716431940121469468212242112399027790125042298337202060263440304609619140625 : Int) = (8521911150275882468480504886614731739042658859310214321102676318331404661656042249309767440085877472348372601444935004528077688630206481 : Int) * 956616174960505159643253965597701790540578425330602917720170313322009092069542927656505621443060315701023589449715322265625 * 3945913348293792373399225 := rfl
  have hBridge15 : (q11EdgeS003G024082P07LogP5 * (q11EdgeS003G024082P07LogY ^ 2)) = N3.frac (8521911150275882468480504886614731739042658859310214321102676318331404661656042249309767440085877472348372601444935004528077688630206481) (3774724533970407218732921825584847381770755780957855351618809330741000434716431940121469468212242112399027790125042298337202060263440304609619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3774724533970407218732921825584847381770755780957855351618809330741000434716431940121469468212242112399027790125042298337202060263440304609619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3774724533970407218732921825584847381770755780957855351618809330741000434716431940121469468212242112399027790125042298337202060263440304609619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8521911150275882468480504886614731739042658859310214321102676318331404661656042249309767440085877472348372601444935004528077688630206481 : Int) * 3774724533970407218732921825584847381770755780957855351618809330741000434716431940121469468212242112399027790125042298337202060263440304609619140625 = (8521911150275882468480504886614731739042658859310214321102676318331404661656042249309767440085877472348372601444935004528077688630206481 : Int) * 3774724533970407218732921825584847381770755780957855351618809330741000434716431940121469468212242112399027790125042298337202060263440304609619140625 := rfl
  have hBridge19 : (q11EdgeS003G024082P07LogP5 * (q11EdgeS003G024082P07LogY ^ 2)) = q11EdgeS003G024082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P07LogY ^ 2) 5 q11EdgeS003G024082P07LogP5 q11EdgeS003G024082P07LogP6 q11EdgeS003G024082P07LogP5_exact hBridge19
def q11EdgeS003G024082P07LogPositive : QI := ⟨((525875914799 : Rat) / 1099511627776), ((525875914803 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G024082P07LogPositive_exact : logPos q11EdgeS003G024082P07LogArgument q11EdgeS003G024082P07LogK = q11EdgeS003G024082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G024082P07LogArgument q11EdgeS003G024082P07LogK q11EdgeS003G024082P07LogDown q11EdgeS003G024082P07LogUp q11EdgeS003G024082P07LogY q11EdgeS003G024082P07LogH0 q11EdgeS003G024082P07LogP6 q11EdgeS003G024082P07LogPositive
    q11EdgeS003G024082P07LogDown_exact q11EdgeS003G024082P07LogUp_exact q11EdgeS003G024082P07LogY_exact q11EdgeS003G024082P07LogH0_exact q11EdgeS003G024082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P07LogDown = N3.frac (886920688789) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G024082P07LogUp = N3.frac (443460344395) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G024082P07LogY = N3.frac (-212590938987) (1986432316565) := rfl
  have hBridge7 : q11EdgeS003G024082P07LogH0 = N3.frac (10563230847463542497962923193110888305483346261078050220699324155143615894517929284337547743975714879106330960032576698481124) (10522777924565556756075793621574719695946362678636632094921873446542100012764972204221561835873663472711259483946868544921875) := rfl
  have hBridge8 : q11EdgeS003G024082P07LogP6 = N3.frac (8521911150275882468480504886614731739042658859310214321102676318331404661656042249309767440085877472348372601444935004528077688630206481) (3774724533970407218732921825584847381770755780957855351618809330741000434716431940121469468212242112399027790125042298337202060263440304609619140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (886920688789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 886920688788 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G024082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1986432316565 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1986432316564 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-212590938987 : Int) * 1 < (0 : Int) * 1986432316565 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212590938986 rfl
  have hBridge16 : q11EdgeS003G024082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G024082P07LogY) = N3.frac (212590938987) (1986432316565) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-212590938987) (1986432316565))
  have hInt18 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10522777924565556756075793621574719695946362678636632094921873446542100012764972204221561835873663472711259483946868544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20902786129393801728180625362425521408859265655709823728185286043104384417156639806519671350156915652771049838055404513066690923193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-212590938987 : Int) * (10563230847463542497962923193110888305483346261078050220699324155143615894517929284337547743975714879106330960032576698481124 : Int) * (20902786129393801728180625362425521408859265655709823728185286043104384417156639806519671350156915652771049838055404513066690923193359375 : Int) = (-2245647164598718266891317376334804074476381882533438347313611905938271768854024532264184187152740698673802086209714648439198527855181388 : Int) * 1986432316565 * 10522777924565556756075793621574719695946362678636632094921873446542100012764972204221561835873663472711259483946868544921875 := rfl
  have hBridge22 : (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogH0) = N3.frac (-2245647164598718266891317376334804074476381882533438347313611905938271768854024532264184187152740698673802086209714648439198527855181388) (20902786129393801728180625362425521408859265655709823728185286043104384417156639806519671350156915652771049838055404513066690923193359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20902786129393801728180625362425521408859265655709823728185286043104384417156639806519671350156915652771049838055404513066690923193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20902786129393801728180625362425521408859265655709823728185286043104384417156639806519671350156915652771049838055404513066690923193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2245647164598718266891317376334804074476381882533438347313611905938271768854024532264184187152740698673802086209714648439198527855181388 : Int) * (20902786129393801728180625362425521408859265655709823728185286043104384417156639806519671350156915652771049838055404513066690923193359375 : Int) = (-4491294329197436533782634752669608148952763765066876694627223811876543537708049064528368374305481397347604172419429296878397055710362776 : Int) * 1 * 20902786129393801728180625362425521408859265655709823728185286043104384417156639806519671350156915652771049838055404513066690923193359375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogH0)) = N3.frac (-4491294329197436533782634752669608148952763765066876694627223811876543537708049064528368374305481397347604172419429296878397055710362776) (20902786129393801728180625362425521408859265655709823728185286043104384417156639806519671350156915652771049838055404513066690923193359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3774724533970407218732921825584847381770755780957855351618809330741000434716431940121469468212242112399027790125042298337202060263440304609619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7498234800409576048664036566027557270532857357738978320750334041690882761559433947686647963232762728425449882791900403704580136089596458462274997494083251953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (212590938987 : Int) * (8521911150275882468480504886614731739042658859310214321102676318331404661656042249309767440085877472348372601444935004528077688630206481 : Int) * (7498234800409576048664036566027557270532857357738978320750334041690882761559433947686647963232762728425449882791900403704580136089596458462274997494083251953125 : Int) = (1811681093400935118074321964949267788110190295349872789643432687752801438072127056202907012718455955764370659322522645587809132631980209607482974747 : Int) * 1986432316565 * 3774724533970407218732921825584847381770755780957855351618809330741000434716431940121469468212242112399027790125042298337202060263440304609619140625 := rfl
  have hBridge32 : ((-q11EdgeS003G024082P07LogY) * q11EdgeS003G024082P07LogP6) = N3.frac (1811681093400935118074321964949267788110190295349872789643432687752801438072127056202907012718455955764370659322522645587809132631980209607482974747) (7498234800409576048664036566027557270532857357738978320750334041690882761559433947686647963232762728425449882791900403704580136089596458462274997494083251953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1986432316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-212590938987 : Int) * (-212590938987 : Int) * (3945913348293792373399225 : Int) = (45194907339374356586169 : Int) * 1986432316565 * 1986432316565 := rfl
  have hBridge37 : (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogY) = N3.frac (45194907339374356586169) (3945913348293792373399225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G024082P07LogY ^ 2) = (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogY) := pow_two q11EdgeS003G024082P07LogY
  have hBridge39 : (q11EdgeS003G024082P07LogY ^ 2) = N3.frac (45194907339374356586169) (3945913348293792373399225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3945913348293792373399225 - (45194907339374356586169 : Int) * 1) * (3945913348293792373399225 : Int) = (3900718440954418016813056 : Int) * 1 * 3945913348293792373399225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G024082P07LogY ^ 2)) = N3.frac (3900718440954418016813056) (3945913348293792373399225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7498234800409576048664036566027557270532857357738978320750334041690882761559433947686647963232762728425449882791900403704580136089596458462274997494083251953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3945913348293792373399225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7412353029295693100572865473570258644736835503051566417329352830576821597058831840646868105485237755437012166975636511584712854949953890725885535846400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3900718440954418016813056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1811681093400935118074321964949267788110190295349872789643432687752801438072127056202907012718455955764370659322522645587809132631980209607482974747 : Int) * 3945913348293792373399225 * (7412353029295693100572865473570258644736835503051566417329352830576821597058831840646868105485237755437012166975636511584712854949953890725885535846400000000000 : Int) = (1811681093400935118074321964949267788110190295349872789643432687752801438072127056202907012718455955764370659322522645587809132631980209607482974747 : Int) * 7498234800409576048664036566027557270532857357738978320750334041690882761559433947686647963232762728425449882791900403704580136089596458462274997494083251953125 * (3900718440954418016813056 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G024082P07LogY) * q11EdgeS003G024082P07LogP6) / ((1 : Rat) - (q11EdgeS003G024082P07LogY ^ 2))) = N3.frac (1811681093400935118074321964949267788110190295349872789643432687752801438072127056202907012718455955764370659322522645587809132631980209607482974747) (7412353029295693100572865473570258644736835503051566417329352830576821597058831840646868105485237755437012166975636511584712854949953890725885535846400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7412353029295693100572865473570258644736835503051566417329352830576821597058831840646868105485237755437012166975636511584712854949953890725885535846400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3706176514647846550286432736785129322368417751525783208664676415288410798529415920323434052742618877718506083487818255792356427474976945362942767923200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1811681093400935118074321964949267788110190295349872789643432687752801438072127056202907012718455955764370659322522645587809132631980209607482974747 : Int) * (3706176514647846550286432736785129322368417751525783208664676415288410798529415920323434052742618877718506083487818255792356427474976945362942767923200000000000 : Int) = (1811681093400935118074321964949267788110190295349872789643432687752801438072127056202907012718455955764370659322522645587809132631980209607482974747 : Int) * 1 * 7412353029295693100572865473570258644736835503051566417329352830576821597058831840646868105485237755437012166975636511584712854949953890725885535846400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G024082P07LogY) * q11EdgeS003G024082P07LogP6) / ((1 : Rat) - (q11EdgeS003G024082P07LogY ^ 2)))) = N3.frac (1811681093400935118074321964949267788110190295349872789643432687752801438072127056202907012718455955764370659322522645587809132631980209607482974747) (3706176514647846550286432736785129322368417751525783208664676415288410798529415920323434052742618877718506083487818255792356427474976945362942767923200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G024082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G024082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G024082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G024082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((443460344395 : Int) * 1099511627776 - (886920688789 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G024082P07LogUp - q11EdgeS003G024082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (886920688789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (886920688789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (886920688789 : Int) = (1 : Int) * 1099511627776 * (886920688789 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G024082P07LogUp - q11EdgeS003G024082P07LogDown) / q11EdgeS003G024082P07LogDown) = N3.frac (1) (886920688789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (20902786129393801728180625362425521408859265655709823728185286043104384417156639806519671350156915652771049838055404513066690923193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3706176514647846550286432736785129322368417751525783208664676415288410798529415920323434052742618877718506083487818255792356427474976945362942767923200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8153588332225262410630152020927284509210519053356723059062288113634503756764715024711554916033761530980713383673200162743184140444949279798474089431040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4491294329197436533782634752669608148952763765066876694627223811876543537708049064528368374305481397347604172419429296878397055710362776 : Int) * 3706176514647846550286432736785129322368417751525783208664676415288410798529415920323434052742618877718506083487818255792356427474976945362942767923200000000000 - (1811681093400935118074321964949267788110190295349872789643432687752801438072127056202907012718455955764370659322522645587809132631980209607482974747 : Int) * 20902786129393801728180625362425521408859265655709823728185286043104384417156639806519671350156915652771049838055404513066690923193359375) * (8153588332225262410630152020927284509210519053356723059062288113634503756764715024711554916033761530980713383673200162743184140444949279798474089431040000000000 : Int) = (-1751927461369430029870676895509950501172994819318608813596311490833904720807718395785417557399525429372153272632494894671062061844365739792478091244918175864789 : Int) * 20902786129393801728180625362425521408859265655709823728185286043104384417156639806519671350156915652771049838055404513066690923193359375 * 3706176514647846550286432736785129322368417751525783208664676415288410798529415920323434052742618877718506083487818255792356427474976945362942767923200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082P07LogY) * q11EdgeS003G024082P07LogP6) / ((1 : Rat) - (q11EdgeS003G024082P07LogY ^ 2))))) = N3.frac (-1751927461369430029870676895509950501172994819318608813596311490833904720807718395785417557399525429372153272632494894671062061844365739792478091244918175864789) (8153588332225262410630152020927284509210519053356723059062288113634503756764715024711554916033761530980713383673200162743184140444949279798474089431040000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G024082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8153588332225262410630152020927284509210519053356723059062288113634503756764715024711554916033761530980713383673200162743184140444949279798474089431040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (398124430284436641144050391646840063926294875652183743118275786798559753748277100815993892384461012254917645687167976696444538107663539052659867648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1751927461369430029870676895509950501172994819318608813596311490833904720807718395785417557399525429372153272632494894671062061844365739792478091244918175864789 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 8153588332225262410630152020927284509210519053356723059062288113634503756764715024711554916033761530980713383673200162743184140444949279798474089431040000000000) * (398124430284436641144050391646840063926294875652183743118275786798559753748277100815993892384461012254917645687167976696444538107663539052659867648000000000000000000000 : Int) = (190415493289012562322477077804268433825773275030241620437338436780428847292881992657514370480681327111978657154893995448740243674979579969341772494087054981119727650591 : Int) * 8153588332225262410630152020927284509210519053356723059062288113634503756764715024711554916033761530980713383673200162743184140444949279798474089431040000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082P07LogY) * q11EdgeS003G024082P07LogP6) / ((1 : Rat) - (q11EdgeS003G024082P07LogY ^ 2))))) + ((q11EdgeS003G024082P07LogK : Rat) * L2.lo)) = N3.frac (190415493289012562322477077804268433825773275030241620437338436780428847292881992657514370480681327111978657154893995448740243674979579969341772494087054981119727650591) (398124430284436641144050391646840063926294875652183743118275786798559753748277100815993892384461012254917645687167976696444538107663539052659867648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (20902786129393801728180625362425521408859265655709823728185286043104384417156639806519671350156915652771049838055404513066690923193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3706176514647846550286432736785129322368417751525783208664676415288410798529415920323434052742618877718506083487818255792356427474976945362942767923200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (40767941661126312053150760104636422546052595266783615295311440568172518783823575123557774580168807654903566918366000813715920702224746398992370447155200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4491294329197436533782634752669608148952763765066876694627223811876543537708049064528368374305481397347604172419429296878397055710362776 : Int) * 3706176514647846550286432736785129322368417751525783208664676415288410798529415920323434052742618877718506083487818255792356427474976945362942767923200000000000 + (1811681093400935118074321964949267788110190295349872789643432687752801438072127056202907012718455955764370659322522645587809132631980209607482974747 : Int) * 20902786129393801728180625362425521408859265655709823728185286043104384417156639806519671350156915652771049838055404513066690923193359375) * (40767941661126312053150760104636422546052595266783615295311440568172518783823575123557774580168807654903566918366000813715920702224746398992370447155200000000000 : Int) = (-8759637306807293165298563904952117422636090205254619881483860252797368084908030347289500991761163192580960332135658318850214811018896898044486891613226253879511 : Int) * 20902786129393801728180625362425521408859265655709823728185286043104384417156639806519671350156915652771049838055404513066690923193359375 * 3706176514647846550286432736785129322368417751525783208664676415288410798529415920323434052742618877718506083487818255792356427474976945362942767923200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082P07LogY) * q11EdgeS003G024082P07LogP6) / ((1 : Rat) - (q11EdgeS003G024082P07LogY ^ 2))))) = N3.frac (-8759637306807293165298563904952117422636090205254619881483860252797368084908030347289500991761163192580960332135658318850214811018896898044486891613226253879511) (40767941661126312053150760104636422546052595266783615295311440568172518783823575123557774580168807654903566918366000813715920702224746398992370447155200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (40767941661126312053150760104636422546052595266783615295311440568172518783823575123557774580168807654903566918366000813715920702224746398992370447155200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (886920688789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (40767941661126312053150760104636422546052595266783615295311440568172518783823575123557774580168807654903566918366000813715920702224746398992370447155200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8759637306807293165298563904952117422636090205254619881483860252797368084908030347289500991761163192580960332135658318850214811018896898044486891613226253879511 : Int) * 886920688789 + (1 : Int) * 40767941661126312053150760104636422546052595266783615295311440568172518783823575123557774580168807654903566918366000813715920702224746398992370447155200000000000) * (40767941661126312053150760104636422546052595266783615295311440568172518783823575123557774580168807654903566918366000813715920702224746398992370447155200000000000 : Int) = (-8759637306761327452494197157955563660069717975270979105467041212245186019252458595667920299650697269493809168130854657625237373005624710047274462096426253879511 : Int) * 40767941661126312053150760104636422546052595266783615295311440568172518783823575123557774580168807654903566918366000813715920702224746398992370447155200000000000 * 886920688789 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082P07LogY) * q11EdgeS003G024082P07LogP6) / ((1 : Rat) - (q11EdgeS003G024082P07LogY ^ 2))))) + ((q11EdgeS003G024082P07LogUp - q11EdgeS003G024082P07LogDown) / q11EdgeS003G024082P07LogDown)) = N3.frac (-8759637306761327452494197157955563660069717975270979105467041212245186019252458595667920299650697269493809168130854657625237373005624710047274462096426253879511) (40767941661126312053150760104636422546052595266783615295311440568172518783823575123557774580168807654903566918366000813715920702224746398992370447155200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G024082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (40767941661126312053150760104636422546052595266783615295311440568172518783823575123557774580168807654903566918366000813715920702224746398992370447155200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (398124430284436641144050391646840063926294875652183743118275786798559753748277100815993892384461012254917645687167976696444538107663539052659867648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8759637306761327452494197157955563660069717975270979105467041212245186019252458595667920299650697269493809168130854657625237373005624710047274462096426253879511 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 40767941661126312053150760104636422546052595266783615295311440568172518783823575123557774580168807654903566918366000813715920702224746398992370447155200000000000) * (398124430284436641144050391646840063926294875652183743118275786798559753748277100815993892384461012254917645687167976696444538107663539052659867648000000000000000000000 : Int) = (190415493289850674596890703402464870914136623481674251150820554331123390262427352265203237728051966296456342405009118723984154838403115025287396662352576190528188299489 : Int) * 40767941661126312053150760104636422546052595266783615295311440568172518783823575123557774580168807654903566918366000813715920702224746398992370447155200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082P07LogY) * q11EdgeS003G024082P07LogP6) / ((1 : Rat) - (q11EdgeS003G024082P07LogY ^ 2))))) + ((q11EdgeS003G024082P07LogUp - q11EdgeS003G024082P07LogDown) / q11EdgeS003G024082P07LogDown)) + ((q11EdgeS003G024082P07LogK : Rat) * L2.hi)) = N3.frac (190415493289850674596890703402464870914136623481674251150820554331123390262427352265203237728051966296456342405009118723984154838403115025287396662352576190528188299489) (398124430284436641144050391646840063926294875652183743118275786798559753748277100815993892384461012254917645687167976696444538107663539052659867648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (398124430284436641144050391646840063926294875652183743118275786798559753748277100815993892384461012254917645687167976696444538107663539052659867648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (525875914799 : Int) * 398124430284436641144050391646840063926294875652183743118275786798559753748277100815993892384461012254917645687167976696444538107663539052659867648000000000000000000000 ≤ (190415493289012562322477077804268433825773275030241620437338436780428847292881992657514370480681327111978657154893995448740243674979579969341772494087054981119727650591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 313387980917037205582738841746155366201422059282633395196492548304621203387768037250655302315207644401309179752035483541106303836366716660456634588960696247106578415616 rfl
  have hInt115 : (190415493289012562322477077804268433825773275030241620437338436780428847292881992657514370480681327111978657154893995448740243674979579969341772494087054981119727650591 : Int) * 1099511627776 < ((525875914799 : Int)+1) * 398124430284436641144050391646840063926294875652183743118275786798559753748277100815993892384461012254917645687167976696444538107663539052659867648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84736449367399435561311549900684697724872816369550347921783238493938550360509063565338590069253367853608465935132493155338234271296822392203233059039303752893421584383 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082P07LogY) * q11EdgeS003G024082P07LogP6) / ((1 : Rat) - (q11EdgeS003G024082P07LogY ^ 2))))) + ((q11EdgeS003G024082P07LogK : Rat) * L2.lo))) = N3.frac (525875914799) 1099511627776 := root129_rdn_cert (525875914799 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (398124430284436641144050391646840063926294875652183743118275786798559753748277100815993892384461012254917645687167976696444538107663539052659867648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((525875914803 : Int)-1) * 398124430284436641144050391646840063926294875652183743118275786798559753748277100815993892384461012254917645687167976696444538107663539052659867648000000000000000000000 < (190415493289850674596890703402464870914136623481674251150820554331123390262427352265203237728051966296456342405009118723984154838403115025287396662352576190528188299489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40528881163298359537373939635598377995118107308697503073200327714137079060203927312737570876453469339221126448868800180321671784348555696426379178709430383387779006463 rfl
  have hInt119 : (190415493289850674596890703402464870914136623481674251150820554331123390262427352265203237728051966296456342405009118723984154838403115025287396662352576190528188299489 : Int) * 1099511627776 ≤ (525875914803 : Int) * 398124430284436641144050391646840063926294875652183743118275786798559753748277100815993892384461012254917645687167976696444538107663539052659867648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 357595549121138281606676452011241685931176768343486240045075459084422674688073173503256321508007542915696519238299176516122866323314983356233488469290569616612220993536 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082P07LogY) * q11EdgeS003G024082P07LogP6) / ((1 : Rat) - (q11EdgeS003G024082P07LogY ^ 2))))) + ((q11EdgeS003G024082P07LogUp - q11EdgeS003G024082P07LogDown) / q11EdgeS003G024082P07LogDown)) + ((q11EdgeS003G024082P07LogK : Rat) * L2.hi))) = N3.frac (525875914803) 1099511627776 := root129_rup_cert (525875914803 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G024082P07LogPositive.lo = N3.frac (525875914799) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G024082P07LogPositive.hi = N3.frac (525875914803) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (525875914799 : Int) * 1099511627776 = (525875914799 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082P07LogY) * q11EdgeS003G024082P07LogP6) / ((1 : Rat) - (q11EdgeS003G024082P07LogY ^ 2))))) + ((q11EdgeS003G024082P07LogK : Rat) * L2.lo))) = q11EdgeS003G024082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (525875914803 : Int) * 1099511627776 = (525875914803 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G024082P07LogY * q11EdgeS003G024082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082P07LogY) * q11EdgeS003G024082P07LogP6) / ((1 : Rat) - (q11EdgeS003G024082P07LogY ^ 2))))) + ((q11EdgeS003G024082P07LogUp - q11EdgeS003G024082P07LogDown) / q11EdgeS003G024082P07LogDown)) + ((q11EdgeS003G024082P07LogK : Rat) * L2.hi))) = q11EdgeS003G024082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G024082P07LogValue : QI := ⟨((525875914799 : Rat) / 1099511627776), ((525875914803 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G024082P07LogValue_exact : logI q11EdgeS003G024082P07LogArgument = q11EdgeS003G024082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G024082P07LogArgument q11EdgeS003G024082P07LogK q11EdgeS003G024082P07LogPositive q11EdgeS003G024082P07LogValue q11EdgeS003G024082P07LogK_exact q11EdgeS003G024082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P07LogArgument = N3.frac (659445243075107633981238075997123964867609) (408755665420248226779138689181142031640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408755665420248226779138689181142031640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408755665420248226779138689181142031640624 rfl
  have hInt7 : (0 : Int) * 408755665420248226779138689181142031640625 < (659445243075107633981238075997123964867609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 659445243075107633981238075997123964867608 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G024082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G024082P07LogPositive.lo = N3.frac (525875914799) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G024082P07LogPositive.hi = N3.frac (525875914803) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G024082P07LogValue.lo = N3.frac (525875914799) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G024082P07LogValue.hi = N3.frac (525875914803) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (525875914799 : Int) * 1099511627776 = (525875914799 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G024082P07LogPositive.lo = q11EdgeS003G024082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (525875914803 : Int) * 1099511627776 = (525875914803 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G024082P07LogPositive.hi = q11EdgeS003G024082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G024082P07AtanMagnitude : Rat := ((782588602260909809147 : Rat) / 216795578106250000000)
def q11EdgeS003G024082P07AtanReduced : Rat := ((216795578106250000000 : Rat) / 782588602260909809147)
def q11EdgeS003G024082P07AtanRatio : Rat := ((84593710164090190853 : Rat) / 3347149987149889236588)
def q11EdgeS003G024082P07AtanDown : Rat := ((13894173897 : Rat) / 549755813888)
def q11EdgeS003G024082P07AtanUp : Rat := ((27788347795 : Rat) / 1099511627776)
def q11EdgeS003G024082P07AtanIndex : Nat := 1
theorem q11EdgeS003G024082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G024082P07AtanArgument = q11EdgeS003G024082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G024082P07AtanArgument = N3.frac (782588602260909809147) (216795578106250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (216795578106250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216795578106249999999 rfl
  have hInt5 : (0 : Int) * 216795578106250000000 ≤ (782588602260909809147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 782588602260909809147 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G024082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G024082P07AtanMagnitude = N3.frac (782588602260909809147) (216795578106250000000) := rfl
  have hInt8 : (216795578106250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (216795578106250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (782588602260909809147 : Int) * 216795578106250000000 = (782588602260909809147 : Int) * 216795578106250000000 := rfl
  have hBridge11 : q11EdgeS003G024082P07AtanArgument = q11EdgeS003G024082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G024082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G024082P07AtanMagnitude = q11EdgeS003G024082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G024082P07AtanMagnitude = N3.frac (782588602260909809147) (216795578106250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (216795578106250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216795578106249999999 rfl
  have hInt5 : (1 : Int) * 216795578106250000000 < (782588602260909809147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 565793024154659809146 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G024082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (216795578106250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (782588602260909809147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (782588602260909809147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 216795578106250000000 * (782588602260909809147 : Int) = (216795578106250000000 : Int) * 1 * (782588602260909809147 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G024082P07AtanMagnitude) = N3.frac (216795578106250000000) (782588602260909809147) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G024082P07AtanReduced = N3.frac (216795578106250000000) (782588602260909809147) := rfl
  have hInt14 : (782588602260909809147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (782588602260909809147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (216795578106250000000 : Int) * 782588602260909809147 = (216795578106250000000 : Int) * 782588602260909809147 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G024082P07AtanMagnitude) = q11EdgeS003G024082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G024082P07AtanIndex_exact : atIdx q11EdgeS003G024082P07AtanReduced = q11EdgeS003G024082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G024082P07AtanReduced = N3.frac (216795578106250000000) (782588602260909809147) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (782588602260909809147 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782588602260909809146 rfl
  have hInt12 : (1 : Int) * 782588602260909809147 ≤ (216795578106250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 951776022589090190853 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G024082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (782588602260909809147 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782588602260909809146 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (216795578106250000000 : Int) * 8 < (3 : Int) * 782588602260909809147 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 613401181932729427440 rfl
  have hBridge25 : q11EdgeS003G024082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G024082P07AtanIndex]
theorem q11EdgeS003G024082P07AtanRatio_exact : (q11EdgeS003G024082P07AtanReduced - (q11EdgeS003G024082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G024082P07AtanReduced * ((q11EdgeS003G024082P07AtanIndex : Rat) / 4)) = q11EdgeS003G024082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G024082P07AtanReduced = N3.frac (216795578106250000000) (782588602260909809147) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G024082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G024082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G024082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G024082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (782588602260909809147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3130354409043639236588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((216795578106250000000 : Int) * 4 - (1 : Int) * 782588602260909809147) * (3130354409043639236588 : Int) = (84593710164090190853 : Int) * 782588602260909809147 * 4 := rfl
  have hBridge16 : (q11EdgeS003G024082P07AtanReduced - ((q11EdgeS003G024082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (84593710164090190853) (3130354409043639236588) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (782588602260909809147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (782588602260909809147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (216795578106250000000 : Int) * (1 : Int) * (782588602260909809147 : Int) = (54198894526562500000 : Int) * 782588602260909809147 * 4 := rfl
  have hBridge22 : (q11EdgeS003G024082P07AtanReduced * ((q11EdgeS003G024082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (54198894526562500000) (782588602260909809147) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (782588602260909809147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (782588602260909809147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 782588602260909809147 + (54198894526562500000 : Int) * 1) * (782588602260909809147 : Int) = (836787496787472309147 : Int) * 1 * 782588602260909809147 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G024082P07AtanReduced * ((q11EdgeS003G024082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (836787496787472309147) (782588602260909809147) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3130354409043639236588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (782588602260909809147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3347149987149889236588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (836787496787472309147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (84593710164090190853 : Int) * 782588602260909809147 * (3347149987149889236588 : Int) = (84593710164090190853 : Int) * 3130354409043639236588 * (836787496787472309147 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G024082P07AtanReduced - ((q11EdgeS003G024082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G024082P07AtanReduced * ((q11EdgeS003G024082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (84593710164090190853) (3347149987149889236588) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G024082P07AtanRatio = N3.frac (84593710164090190853) (3347149987149889236588) := rfl
  have hInt35 : (3347149987149889236588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3347149987149889236588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (84593710164090190853 : Int) * 3347149987149889236588 = (84593710164090190853 : Int) * 3347149987149889236588 := rfl
  have hBridge38 : ((q11EdgeS003G024082P07AtanReduced - ((q11EdgeS003G024082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G024082P07AtanReduced * ((q11EdgeS003G024082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G024082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G024082P07AtanDown_exact : rdn q11EdgeS003G024082P07AtanRatio = q11EdgeS003G024082P07AtanDown := by
  have hBridge1 : q11EdgeS003G024082P07AtanRatio = N3.frac (84593710164090190853) (3347149987149889236588) := rfl
  have hInt2 : 0 < (3347149987149889236588 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (27788347794 : Int) * 3347149987149889236588 ≤ (84593710164090190853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 526208891972042046056 rfl
  have hInt4 : (84593710164090190853 : Int) * 1099511627776 < ((27788347794 : Int)+1) * 3347149987149889236588 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2820941095177847190531 rfl
  have hBridge5 : (rdn q11EdgeS003G024082P07AtanRatio) = N3.frac (27788347794) 1099511627776 := root129_rdn_cert (27788347794 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G024082P07AtanDown = N3.frac (13894173897) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27788347794 : Int) * 549755813888 = (13894173897 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G024082P07AtanRatio) = q11EdgeS003G024082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G024082P07AtanUp_exact : rup q11EdgeS003G024082P07AtanRatio = q11EdgeS003G024082P07AtanUp := by
  have hBridge1 : q11EdgeS003G024082P07AtanRatio = N3.frac (84593710164090190853) (3347149987149889236588) := rfl
  have hInt2 : 0 < (3347149987149889236588 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((27788347795 : Int)-1) * 3347149987149889236588 < (84593710164090190853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 526208891972042046055 rfl
  have hInt4 : (84593710164090190853 : Int) * 1099511627776 ≤ (27788347795 : Int) * 3347149987149889236588 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2820941095177847190532 rfl
  have hBridge5 : (rup q11EdgeS003G024082P07AtanRatio) = N3.frac (27788347795) 1099511627776 := root129_rup_cert (27788347795 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G024082P07AtanUp = N3.frac (27788347795) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27788347795 : Int) * 1099511627776 = (27788347795 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G024082P07AtanRatio) = q11EdgeS003G024082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G024082P07AtanH0 : Rat := ((970658800866831340249081350571467493219688387831829035014999399876148047036559103987918506101223850624074522279735736493 : Rat) / (385 * 2 ^ 390))
def q11EdgeS003G024082P07AtanH1 : Rat := ((3211093705877086574408247102084292920673837161147387460240200598538496916740170886525993904500649 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS003G024082P07AtanH2 : Rat := ((2124768499900783163997114738512258242663671383239911744183946697566641293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G024082P07AtanH3 : Rat := ((1004283460950361050110156745333306727757356470375 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G024082P07AtanH4 : Rat := ((3322808571325709544942503 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G024082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G024082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G024082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G024082P07AtanP1 : Rat := ((193048068280076166609 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G024082P07AtanP2 : Rat := ((37267556666668949791869781926392326558881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G024082P07AtanP3 : Rat := ((7194429824018715162993784967426133768665819519512290604604529 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G024082P07AtanP4 : Rat := ((1388870779903381284106879501893819966518856875172105134863904857298415406759972161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G024082P07AtanP5 : Rat := ((268118821150990587514783378799375032811790457290678223689283908938682225089482128510233415836437772049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G024082P07AtanP6 : Rat := ((51759820492729960829607365649912774542910475475671811348628383844708584747278799268496915714424999031569175869456487311841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G024082P07AtanH6_exact : hsum (-q11EdgeS003G024082P07AtanDown ^ 2) 6 0 = q11EdgeS003G024082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G024082P07AtanDown = N3.frac (13894173897) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13894173897 : Int) * (13894173897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (193048068280076166609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanDown) = N3.frac (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P07AtanDown ^ 2) = (q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanDown) := pow_two q11EdgeS003G024082P07AtanDown
  have hBridge8 : (q11EdgeS003G024082P07AtanDown ^ 2) = N3.frac (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P07AtanDown ^ 2)) = N3.frac (-193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G024082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G024082P07AtanH5_exact : hsum (-q11EdgeS003G024082P07AtanDown ^ 2) 5 1 = q11EdgeS003G024082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G024082P07AtanDown = N3.frac (13894173897) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13894173897 : Int) * (13894173897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (193048068280076166609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanDown) = N3.frac (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P07AtanDown ^ 2) = (q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanDown) := pow_two q11EdgeS003G024082P07AtanDown
  have hBridge8 : (q11EdgeS003G024082P07AtanDown ^ 2) = N3.frac (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P07AtanDown ^ 2)) = N3.frac (-193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-193048068280076166609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P07AtanDown ^ 2)) * q11EdgeS003G024082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G024082P07AtanDown ^ 2)) * q11EdgeS003G024082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G024082P07AtanDown ^ 2)) * q11EdgeS003G024082P07AtanH6)) = q11EdgeS003G024082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P07AtanDown ^ 2) 5 0 q11EdgeS003G024082P07AtanH6 q11EdgeS003G024082P07AtanH5 q11EdgeS003G024082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_be4f9f73e68b2b1a : q11EdgeS003G024082P07AtanH4 = N3.frac (3322808571325709544942503) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G024082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P07AtanH4_exact : hsum (-q11EdgeS003G024082P07AtanDown ^ 2) 4 2 = q11EdgeS003G024082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G024082P07AtanDown = N3.frac (13894173897) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13894173897 : Int) * (13894173897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (193048068280076166609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanDown) = N3.frac (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P07AtanDown ^ 2) = (q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanDown) := pow_two q11EdgeS003G024082P07AtanDown
  have hBridge8 : (q11EdgeS003G024082P07AtanDown ^ 2) = N3.frac (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P07AtanDown ^ 2)) = N3.frac (-193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P07AtanH4 = N3.frac (3322808571325709544942503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_be4f9f73e68b2b1a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-193048068280076166609 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-193048068280076166609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P07AtanDown ^ 2)) * q11EdgeS003G024082P07AtanH5) = N3.frac (-193048068280076166609) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-193048068280076166609 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322808571325709544942503 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G024082P07AtanDown ^ 2)) * q11EdgeS003G024082P07AtanH5)) = N3.frac (3322808571325709544942503) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322808571325709544942503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322808571325709544942503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G024082P07AtanDown ^ 2)) * q11EdgeS003G024082P07AtanH5)) = q11EdgeS003G024082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P07AtanDown ^ 2) 4 1 q11EdgeS003G024082P07AtanH5 q11EdgeS003G024082P07AtanH4 q11EdgeS003G024082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_70a50903120576f4 : q11EdgeS003G024082P07AtanH3 = N3.frac (1004283460950361050110156745333306727757356470375) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G024082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P07AtanH3_exact : hsum (-q11EdgeS003G024082P07AtanDown ^ 2) 3 3 = q11EdgeS003G024082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G024082P07AtanDown = N3.frac (13894173897) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13894173897 : Int) * (13894173897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (193048068280076166609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanDown) = N3.frac (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P07AtanDown ^ 2) = (q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanDown) := pow_two q11EdgeS003G024082P07AtanDown
  have hBridge8 : (q11EdgeS003G024082P07AtanDown ^ 2) = N3.frac (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P07AtanDown ^ 2)) = N3.frac (-193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P07AtanH3 = N3.frac (1004283460950361050110156745333306727757356470375) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_70a50903120576f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P07AtanH4 = N3.frac (3322808571325709544942503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_be4f9f73e68b2b1a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-193048068280076166609 : Int) * (3322808571325709544942503 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-71273530662100879268082451305406893728164703 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P07AtanDown ^ 2)) * q11EdgeS003G024082P07AtanH4) = N3.frac (-71273530662100879268082451305406893728164703) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-71273530662100879268082451305406893728164703 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004283460950361050110156745333306727757356470375 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G024082P07AtanDown ^ 2)) * q11EdgeS003G024082P07AtanH4)) = N3.frac (1004283460950361050110156745333306727757356470375) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004283460950361050110156745333306727757356470375 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004283460950361050110156745333306727757356470375 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G024082P07AtanDown ^ 2)) * q11EdgeS003G024082P07AtanH4)) = q11EdgeS003G024082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P07AtanDown ^ 2) 3 2 q11EdgeS003G024082P07AtanH4 q11EdgeS003G024082P07AtanH3 q11EdgeS003G024082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a433200698f69eaa : q11EdgeS003G024082P07AtanH2 = N3.frac (2124768499900783163997114738512258242663671383239911744183946697566641293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G024082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P07AtanH2_exact : hsum (-q11EdgeS003G024082P07AtanDown ^ 2) 2 4 = q11EdgeS003G024082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G024082P07AtanDown = N3.frac (13894173897) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13894173897 : Int) * (13894173897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (193048068280076166609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanDown) = N3.frac (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P07AtanDown ^ 2) = (q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanDown) := pow_two q11EdgeS003G024082P07AtanDown
  have hBridge8 : (q11EdgeS003G024082P07AtanDown ^ 2) = N3.frac (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P07AtanDown ^ 2)) = N3.frac (-193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P07AtanH2 = N3.frac (2124768499900783163997114738512258242663671383239911744183946697566641293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a433200698f69eaa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P07AtanH3 = N3.frac (1004283460950361050110156745333306727757356470375) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_70a50903120576f4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-193048068280076166609 : Int) * (1004283460950361050110156745333306727757356470375 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-193874982142096506558013413813119338254036037713462961222152672708375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P07AtanDown ^ 2)) * q11EdgeS003G024082P07AtanH3) = N3.frac (-193874982142096506558013413813119338254036037713462961222152672708375) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-193874982142096506558013413813119338254036037713462961222152672708375 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2124768499900783163997114738512258242663671383239911744183946697566641293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G024082P07AtanDown ^ 2)) * q11EdgeS003G024082P07AtanH3)) = N3.frac (2124768499900783163997114738512258242663671383239911744183946697566641293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2124768499900783163997114738512258242663671383239911744183946697566641293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2124768499900783163997114738512258242663671383239911744183946697566641293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G024082P07AtanDown ^ 2)) * q11EdgeS003G024082P07AtanH3)) = q11EdgeS003G024082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P07AtanDown ^ 2) 2 3 q11EdgeS003G024082P07AtanH3 q11EdgeS003G024082P07AtanH2 q11EdgeS003G024082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0785061d29fd97db : q11EdgeS003G024082P07AtanH1 = N3.frac (3211093705877086574408247102084292920673837161147387460240200598538496916740170886525993904500649) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G024082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P07AtanH1_exact : hsum (-q11EdgeS003G024082P07AtanDown ^ 2) 1 5 = q11EdgeS003G024082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G024082P07AtanDown = N3.frac (13894173897) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13894173897 : Int) * (13894173897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (193048068280076166609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanDown) = N3.frac (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P07AtanDown ^ 2) = (q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanDown) := pow_two q11EdgeS003G024082P07AtanDown
  have hBridge8 : (q11EdgeS003G024082P07AtanDown ^ 2) = N3.frac (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P07AtanDown ^ 2)) = N3.frac (-193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P07AtanH1 = N3.frac (3211093705877086574408247102084292920673837161147387460240200598538496916740170886525993904500649) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0785061d29fd97db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P07AtanH2 = N3.frac (2124768499900783163997114738512258242663671383239911744183946697566641293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a433200698f69eaa
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-193048068280076166609 : Int) * (2124768499900783163997114738512258242663671383239911744183946697566641293 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-410182454448201397880336903253354725962145642682456520989148158462739244873521885658807185437 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P07AtanDown ^ 2)) * q11EdgeS003G024082P07AtanH2) = N3.frac (-410182454448201397880336903253354725962145642682456520989148158462739244873521885658807185437) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-410182454448201397880336903253354725962145642682456520989148158462739244873521885658807185437 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3211093705877086574408247102084292920673837161147387460240200598538496916740170886525993904500649 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G024082P07AtanDown ^ 2)) * q11EdgeS003G024082P07AtanH2)) = N3.frac (3211093705877086574408247102084292920673837161147387460240200598538496916740170886525993904500649) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3211093705877086574408247102084292920673837161147387460240200598538496916740170886525993904500649 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3211093705877086574408247102084292920673837161147387460240200598538496916740170886525993904500649 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G024082P07AtanDown ^ 2)) * q11EdgeS003G024082P07AtanH2)) = q11EdgeS003G024082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P07AtanDown ^ 2) 1 4 q11EdgeS003G024082P07AtanH2 q11EdgeS003G024082P07AtanH1 q11EdgeS003G024082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_acafb7c0921f2b52 : q11EdgeS003G024082P07AtanH0 = N3.frac (970658800866831340249081350571467493219688387831829035014999399876148047036559103987918506101223850624074522279735736493) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G024082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P07AtanH0_exact : hsum (-q11EdgeS003G024082P07AtanDown ^ 2) 0 6 = q11EdgeS003G024082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G024082P07AtanDown = N3.frac (13894173897) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13894173897 : Int) * (13894173897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (193048068280076166609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanDown) = N3.frac (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P07AtanDown ^ 2) = (q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanDown) := pow_two q11EdgeS003G024082P07AtanDown
  have hBridge8 : (q11EdgeS003G024082P07AtanDown ^ 2) = N3.frac (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P07AtanDown ^ 2)) = N3.frac (-193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P07AtanH0 = N3.frac (970658800866831340249081350571467493219688387831829035014999399876148047036559103987918506101223850624074522279735736493) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_acafb7c0921f2b52
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P07AtanH1 = N3.frac (3211093705877086574408247102084292920673837161147387460240200598538496916740170886525993904500649) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0785061d29fd97db
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-193048068280076166609 : Int) * (3211093705877086574408247102084292920673837161147387460240200598538496916740170886525993904500649 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-206631812328627541474197496071150937476387792439570883246549604466537413132165477329014419140470765400791401424209747 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P07AtanDown ^ 2)) * q11EdgeS003G024082P07AtanH1) = N3.frac (-206631812328627541474197496071150937476387792439570883246549604466537413132165477329014419140470765400791401424209747) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-206631812328627541474197496071150937476387792439570883246549604466537413132165477329014419140470765400791401424209747 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970658800866831340249081350571467493219688387831829035014999399876148047036559103987918506101223850624074522279735736493 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G024082P07AtanDown ^ 2)) * q11EdgeS003G024082P07AtanH1)) = N3.frac (970658800866831340249081350571467493219688387831829035014999399876148047036559103987918506101223850624074522279735736493) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970658800866831340249081350571467493219688387831829035014999399876148047036559103987918506101223850624074522279735736493 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970658800866831340249081350571467493219688387831829035014999399876148047036559103987918506101223850624074522279735736493 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G024082P07AtanDown ^ 2)) * q11EdgeS003G024082P07AtanH1)) = q11EdgeS003G024082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P07AtanDown ^ 2) 0 5 q11EdgeS003G024082P07AtanH1 q11EdgeS003G024082P07AtanH0 q11EdgeS003G024082P07AtanH1_exact hBridge33
theorem q11EdgeS003G024082P07AtanP0_exact : (q11EdgeS003G024082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G024082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G024082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G024082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_88d72d28ea99a7fa : q11EdgeS003G024082P07AtanP1 = N3.frac (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G024082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P07AtanP1_exact : (q11EdgeS003G024082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G024082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G024082P07AtanP1 = N3.frac (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_88d72d28ea99a7fa
  have hBridge2 : q11EdgeS003G024082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G024082P07AtanDown = N3.frac (13894173897) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13894173897 : Int) * (13894173897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (193048068280076166609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanDown) = N3.frac (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P07AtanDown ^ 2) = (q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanDown) := pow_two q11EdgeS003G024082P07AtanDown
  have hBridge10 : (q11EdgeS003G024082P07AtanDown ^ 2) = N3.frac (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (193048068280076166609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (193048068280076166609 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P07AtanP0 * (q11EdgeS003G024082P07AtanDown ^ 2)) = N3.frac (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (193048068280076166609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (193048068280076166609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P07AtanP0 * (q11EdgeS003G024082P07AtanDown ^ 2)) = q11EdgeS003G024082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P07AtanDown ^ 2) 0 q11EdgeS003G024082P07AtanP0 q11EdgeS003G024082P07AtanP1 q11EdgeS003G024082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c584ff2bcc949703 : q11EdgeS003G024082P07AtanP2 = N3.frac (37267556666668949791869781926392326558881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G024082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P07AtanP2_exact : (q11EdgeS003G024082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G024082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G024082P07AtanP2 = N3.frac (37267556666668949791869781926392326558881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c584ff2bcc949703
  have hBridge2 : q11EdgeS003G024082P07AtanP1 = N3.frac (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_88d72d28ea99a7fa
  have hBridge3 : q11EdgeS003G024082P07AtanDown = N3.frac (13894173897) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13894173897 : Int) * (13894173897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (193048068280076166609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanDown) = N3.frac (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P07AtanDown ^ 2) = (q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanDown) := pow_two q11EdgeS003G024082P07AtanDown
  have hBridge10 : (q11EdgeS003G024082P07AtanDown ^ 2) = N3.frac (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (193048068280076166609 : Int) * (193048068280076166609 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (37267556666668949791869781926392326558881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P07AtanP1 * (q11EdgeS003G024082P07AtanDown ^ 2)) = N3.frac (37267556666668949791869781926392326558881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37267556666668949791869781926392326558881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (37267556666668949791869781926392326558881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P07AtanP1 * (q11EdgeS003G024082P07AtanDown ^ 2)) = q11EdgeS003G024082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P07AtanDown ^ 2) 1 q11EdgeS003G024082P07AtanP1 q11EdgeS003G024082P07AtanP2 q11EdgeS003G024082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1ffaebfd3a50f223 : q11EdgeS003G024082P07AtanP3 = N3.frac (7194429824018715162993784967426133768665819519512290604604529) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G024082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P07AtanP3_exact : (q11EdgeS003G024082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G024082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G024082P07AtanP3 = N3.frac (7194429824018715162993784967426133768665819519512290604604529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1ffaebfd3a50f223
  have hBridge2 : q11EdgeS003G024082P07AtanP2 = N3.frac (37267556666668949791869781926392326558881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c584ff2bcc949703
  have hBridge3 : q11EdgeS003G024082P07AtanDown = N3.frac (13894173897) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13894173897 : Int) * (13894173897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (193048068280076166609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanDown) = N3.frac (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P07AtanDown ^ 2) = (q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanDown) := pow_two q11EdgeS003G024082P07AtanDown
  have hBridge10 : (q11EdgeS003G024082P07AtanDown ^ 2) = N3.frac (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37267556666668949791869781926392326558881 : Int) * (193048068280076166609 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (7194429824018715162993784967426133768665819519512290604604529 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P07AtanP2 * (q11EdgeS003G024082P07AtanDown ^ 2)) = N3.frac (7194429824018715162993784967426133768665819519512290604604529) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7194429824018715162993784967426133768665819519512290604604529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (7194429824018715162993784967426133768665819519512290604604529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P07AtanP2 * (q11EdgeS003G024082P07AtanDown ^ 2)) = q11EdgeS003G024082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P07AtanDown ^ 2) 2 q11EdgeS003G024082P07AtanP2 q11EdgeS003G024082P07AtanP3 q11EdgeS003G024082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4e7fadfd2afde74d : q11EdgeS003G024082P07AtanP4 = N3.frac (1388870779903381284106879501893819966518856875172105134863904857298415406759972161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G024082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P07AtanP4_exact : (q11EdgeS003G024082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G024082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G024082P07AtanP4 = N3.frac (1388870779903381284106879501893819966518856875172105134863904857298415406759972161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4e7fadfd2afde74d
  have hBridge2 : q11EdgeS003G024082P07AtanP3 = N3.frac (7194429824018715162993784967426133768665819519512290604604529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1ffaebfd3a50f223
  have hBridge3 : q11EdgeS003G024082P07AtanDown = N3.frac (13894173897) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13894173897 : Int) * (13894173897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (193048068280076166609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanDown) = N3.frac (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P07AtanDown ^ 2) = (q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanDown) := pow_two q11EdgeS003G024082P07AtanDown
  have hBridge10 : (q11EdgeS003G024082P07AtanDown ^ 2) = N3.frac (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7194429824018715162993784967426133768665819519512290604604529 : Int) * (193048068280076166609 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1388870779903381284106879501893819966518856875172105134863904857298415406759972161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P07AtanP3 * (q11EdgeS003G024082P07AtanDown ^ 2)) = N3.frac (1388870779903381284106879501893819966518856875172105134863904857298415406759972161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1388870779903381284106879501893819966518856875172105134863904857298415406759972161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1388870779903381284106879501893819966518856875172105134863904857298415406759972161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P07AtanP3 * (q11EdgeS003G024082P07AtanDown ^ 2)) = q11EdgeS003G024082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P07AtanDown ^ 2) 3 q11EdgeS003G024082P07AtanP3 q11EdgeS003G024082P07AtanP4 q11EdgeS003G024082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_26d0efea7eef0fcc : q11EdgeS003G024082P07AtanP5 = N3.frac (268118821150990587514783378799375032811790457290678223689283908938682225089482128510233415836437772049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G024082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P07AtanP5_exact : (q11EdgeS003G024082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G024082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G024082P07AtanP5 = N3.frac (268118821150990587514783378799375032811790457290678223689283908938682225089482128510233415836437772049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_26d0efea7eef0fcc
  have hBridge2 : q11EdgeS003G024082P07AtanP4 = N3.frac (1388870779903381284106879501893819966518856875172105134863904857298415406759972161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4e7fadfd2afde74d
  have hBridge3 : q11EdgeS003G024082P07AtanDown = N3.frac (13894173897) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13894173897 : Int) * (13894173897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (193048068280076166609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanDown) = N3.frac (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P07AtanDown ^ 2) = (q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanDown) := pow_two q11EdgeS003G024082P07AtanDown
  have hBridge10 : (q11EdgeS003G024082P07AtanDown ^ 2) = N3.frac (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1388870779903381284106879501893819966518856875172105134863904857298415406759972161 : Int) * (193048068280076166609 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (268118821150990587514783378799375032811790457290678223689283908938682225089482128510233415836437772049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P07AtanP4 * (q11EdgeS003G024082P07AtanDown ^ 2)) = N3.frac (268118821150990587514783378799375032811790457290678223689283908938682225089482128510233415836437772049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (268118821150990587514783378799375032811790457290678223689283908938682225089482128510233415836437772049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (268118821150990587514783378799375032811790457290678223689283908938682225089482128510233415836437772049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P07AtanP4 * (q11EdgeS003G024082P07AtanDown ^ 2)) = q11EdgeS003G024082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P07AtanDown ^ 2) 4 q11EdgeS003G024082P07AtanP4 q11EdgeS003G024082P07AtanP5 q11EdgeS003G024082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b7bedd8745bbfa5b : q11EdgeS003G024082P07AtanP6 = N3.frac (51759820492729960829607365649912774542910475475671811348628383844708584747278799268496915714424999031569175869456487311841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G024082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P07AtanP6_exact : (q11EdgeS003G024082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G024082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G024082P07AtanP6 = N3.frac (51759820492729960829607365649912774542910475475671811348628383844708584747278799268496915714424999031569175869456487311841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b7bedd8745bbfa5b
  have hBridge2 : q11EdgeS003G024082P07AtanP5 = N3.frac (268118821150990587514783378799375032811790457290678223689283908938682225089482128510233415836437772049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_26d0efea7eef0fcc
  have hBridge3 : q11EdgeS003G024082P07AtanDown = N3.frac (13894173897) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13894173897 : Int) * (13894173897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (193048068280076166609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanDown) = N3.frac (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P07AtanDown ^ 2) = (q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanDown) := pow_two q11EdgeS003G024082P07AtanDown
  have hBridge10 : (q11EdgeS003G024082P07AtanDown ^ 2) = N3.frac (193048068280076166609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (268118821150990587514783378799375032811790457290678223689283908938682225089482128510233415836437772049 : Int) * (193048068280076166609 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (51759820492729960829607365649912774542910475475671811348628383844708584747278799268496915714424999031569175869456487311841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P07AtanP5 * (q11EdgeS003G024082P07AtanDown ^ 2)) = N3.frac (51759820492729960829607365649912774542910475475671811348628383844708584747278799268496915714424999031569175869456487311841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51759820492729960829607365649912774542910475475671811348628383844708584747278799268496915714424999031569175869456487311841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (51759820492729960829607365649912774542910475475671811348628383844708584747278799268496915714424999031569175869456487311841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P07AtanP5 * (q11EdgeS003G024082P07AtanDown ^ 2)) = q11EdgeS003G024082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P07AtanDown ^ 2) 5 q11EdgeS003G024082P07AtanP5 q11EdgeS003G024082P07AtanP6 q11EdgeS003G024082P07AtanP5_exact hBridge19
def q11EdgeS003G024082P07AtanSeries : QI := ⟨((52988587256517932001707284822306172716878513119208209689016162954984533592028211847258671360142259214827815933809051955374418901900688626328168720836631767 : Rat) / (5005 * 2 ^ 507)), ((52988587258425201471783931184233644350253387262271158741718219856751479783065739058073793018339532837703833839847128019808271457974963203668407189600166697 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G024082P07AtanShifted : QI := ⟨((54047084561630475322329775606533642353215905433492828081484934502648197735795450230740798354408177269142215996639379558237668678736039855649454876865028991437744429055783 : Rat) / (477313995361328125 * 2 ^ 507)), ((54047084561812366713537544645688900559448488845454785564247671397496163381061666391985127422482847587417367650876498331021724450250287248792434341894807182661973171257561 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G024082P07AtanPositive : QI := ⟨((260099141817046369858361443905002810282150806048370173174464653996826443419403579547259202380304252991557741208686396287172573719505193645943673676478333878311943383269159 : Rat) / (477313995361328125 * 2 ^ 507)), ((260099141817228261250569171439795287119939542684979477688284781848732852623713000865810730523757670633269829313856812808158545253596250008532523037077701693085482994647257 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G024082P07AtanValue : QI := ⟨((1429969503985 : Rat) / 1099511627776), ((1429969503987 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4f3699fc6cc7d4b9 : q11EdgeS003G024082P07AtanSeries.lo = N3.frac (52988587256517932001707284822306172716878513119208209689016162954984533592028211847258671360142259214827815933809051955374418901900688626328168720836631767) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G024082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_84f8714717af63e8 : q11EdgeS003G024082P07AtanSeries.hi = N3.frac (52988587258425201471783931184233644350253387262271158741718219856751479783065739058073793018339532837703833839847128019808271457974963203668407189600166697) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G024082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P07AtanSeries_exact : atser q11EdgeS003G024082P07AtanRatio = q11EdgeS003G024082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G024082P07AtanRatio q11EdgeS003G024082P07AtanDown q11EdgeS003G024082P07AtanUp q11EdgeS003G024082P07AtanH0 q11EdgeS003G024082P07AtanP6 q11EdgeS003G024082P07AtanSeries
    q11EdgeS003G024082P07AtanDown_exact q11EdgeS003G024082P07AtanUp_exact q11EdgeS003G024082P07AtanH0_exact q11EdgeS003G024082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P07AtanDown = N3.frac (13894173897) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G024082P07AtanUp = N3.frac (27788347795) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G024082P07AtanH0 = N3.frac (970658800866831340249081350571467493219688387831829035014999399876148047036559103987918506101223850624074522279735736493) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_acafb7c0921f2b52
  have hBridge7 : q11EdgeS003G024082P07AtanP6 = N3.frac (51759820492729960829607365649912774542910475475671811348628383844708584747278799268496915714424999031569175869456487311841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b7bedd8745bbfa5b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (13894173897 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13894173897 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G024082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (13894173897 : Int) * (970658800866831340249081350571467493219688387831829035014999399876148047036559103987918506101223850624074522279735736493 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (13486502173897248980790311579339589677277018884687011404072103665229841228042887707326645910834859665094843387241849202039110923221 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanH0) = N3.frac (13486502173897248980790311579339589677277018884687011404072103665229841228042887707326645910834859665094843387241849202039110923221) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13894173897 : Int) * (51759820492729960829607365649912774542910475475671811348628383844708584747278799268496915714424999031569175869456487311841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (719159946803494300028563124571952512380952834761937939778820857568446519767453434577852540744372927908678722315204605585492921214377 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanP6) = N3.frac (719159946803494300028563124571952512380952834761937939778820857568446519767453434577852540744372927908678722315204605585492921214377) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (719159946803494300028563124571952512380952834761937939778820857568446519767453434577852540744372927908678722315204605585492921214377 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (719159946803494300028563124571952512380952834761937939778820857568446519767453434577852540744372927908678722315204605585492921214377 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanP6) / (13 : Rat)) = N3.frac (719159946803494300028563124571952512380952834761937939778820857568446519767453434577852540744372927908678722315204605585492921214377) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((13486502173897248980790311579339589677277018884687011404072103665229841228042887707326645910834859665094843387241849202039110923221 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (719159946803494300028563124571952512380952834761937939778820857568446519767453434577852540744372927908678722315204605585492921214377 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (52988587256517932001707284822306172716878513119208209689016162954984533592028211847258671360142259214827815933809051955374418901900688626328168720836631767 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanH0) - ((q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanP6) / (13 : Rat))) = N3.frac (52988587256517932001707284822306172716878513119208209689016162954984533592028211847258671360142259214827815933809051955374418901900688626328168720836631767) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((13486502173897248980790311579339589677277018884687011404072103665229841228042887707326645910834859665094843387241849202039110923221 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (719159946803494300028563124571952512380952834761937939778820857568446519767453434577852540744372927908678722315204605585492921214377 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (52988587256517932002261037981344863327900506725128613123549496637751225805657903907586375180363198359452762390182219109864101518083396172628998270171702057 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanH0) + ((q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanP6) / (13 : Rat))) = N3.frac (52988587256517932002261037981344863327900506725128613123549496637751225805657903907586375180363198359452762390182219109864101518083396172628998270171702057) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((27788347795 : Int) * 549755813888 - (13894173897 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G024082P07AtanUp - q11EdgeS003G024082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((52988587256517932002261037981344863327900506725128613123549496637751225805657903907586375180363198359452762390182219109864101518083396172628998270171702057 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (52988587258425201471783931184233644350253387262271158741718219856751479783065739058073793018339532837703833839847128019808271457974963203668407189600166697 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanH0) + ((q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G024082P07AtanUp - q11EdgeS003G024082P07AtanDown)) = N3.frac (52988587258425201471783931184233644350253387262271158741718219856751479783065739058073793018339532837703833839847128019808271457974963203668407189600166697) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G024082P07AtanSeries.lo = N3.frac (52988587256517932001707284822306172716878513119208209689016162954984533592028211847258671360142259214827815933809051955374418901900688626328168720836631767) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4f3699fc6cc7d4b9
  have hBridge52 : q11EdgeS003G024082P07AtanSeries.hi = N3.frac (52988587258425201471783931184233644350253387262271158741718219856751479783065739058073793018339532837703833839847128019808271457974963203668407189600166697) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_84f8714717af63e8
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (52988587256517932001707284822306172716878513119208209689016162954984533592028211847258671360142259214827815933809051955374418901900688626328168720836631767 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (52988587256517932001707284822306172716878513119208209689016162954984533592028211847258671360142259214827815933809051955374418901900688626328168720836631767 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanH0) - ((q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanP6) / (13 : Rat))) = q11EdgeS003G024082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (52988587258425201471783931184233644350253387262271158741718219856751479783065739058073793018339532837703833839847128019808271457974963203668407189600166697 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (52988587258425201471783931184233644350253387262271158741718219856751479783065739058073793018339532837703833839847128019808271457974963203668407189600166697 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanH0) + ((q11EdgeS003G024082P07AtanDown * q11EdgeS003G024082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G024082P07AtanUp - q11EdgeS003G024082P07AtanDown)) = q11EdgeS003G024082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ef8b89ad110ed65e : q11EdgeS003G024082P07AtanShifted.lo = N3.frac (54047084561630475322329775606533642353215905433492828081484934502648197735795450230740798354408177269142215996639379558237668678736039855649454876865028991437744429055783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G024082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a1fb84312b405334 : q11EdgeS003G024082P07AtanShifted.hi = N3.frac (54047084561812366713537544645688900559448488845454785564247671397496163381061666391985127422482847587417367650876498331021724450250287248792434341894807182661973171257561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G024082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P07AtanShifted_exact : atanS q11EdgeS003G024082P07AtanReduced = q11EdgeS003G024082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G024082P07AtanReduced q11EdgeS003G024082P07AtanRatio q11EdgeS003G024082P07AtanIndex q11EdgeS003G024082P07AtanSeries q11EdgeS003G024082P07AtanShifted
    q11EdgeS003G024082P07AtanIndex_exact q11EdgeS003G024082P07AtanRatio_exact q11EdgeS003G024082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G024082P07AtanSeries.lo = N3.frac (52988587256517932001707284822306172716878513119208209689016162954984533592028211847258671360142259214827815933809051955374418901900688626328168720836631767) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4f3699fc6cc7d4b9
  have hBridge9 : q11EdgeS003G024082P07AtanSeries.hi = N3.frac (52988587258425201471783931184233644350253387262271158741718219856751479783065739058073793018339532837703833839847128019808271457974963203668407189600166697) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_84f8714717af63e8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (52988587256517932001707284822306172716878513119208209689016162954984533592028211847258671360142259214827815933809051955374418901900688626328168720836631767 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (54047084561630475322329775606533642353215905433492828081484934502648197735795450230740798354408177269142215996639379558237668678736039855649454876865028991437744429055783 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G024082P07AtanSeries.lo) = N3.frac (54047084561630475322329775606533642353215905433492828081484934502648197735795450230740798354408177269142215996639379558237668678736039855649454876865028991437744429055783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (52988587258425201471783931184233644350253387262271158741718219856751479783065739058073793018339532837703833839847128019808271457974963203668407189600166697 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (54047084561812366713537544645688900559448488845454785564247671397496163381061666391985127422482847587417367650876498331021724450250287248792434341894807182661973171257561 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G024082P07AtanSeries.hi) = N3.frac (54047084561812366713537544645688900559448488845454785564247671397496163381061666391985127422482847587417367650876498331021724450250287248792434341894807182661973171257561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G024082P07AtanShifted.lo = N3.frac (54047084561630475322329775606533642353215905433492828081484934502648197735795450230740798354408177269142215996639379558237668678736039855649454876865028991437744429055783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef8b89ad110ed65e
  have hBridge21 : q11EdgeS003G024082P07AtanShifted.hi = N3.frac (54047084561812366713537544645688900559448488845454785564247671397496163381061666391985127422482847587417367650876498331021724450250287248792434341894807182661973171257561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a1fb84312b405334
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (54047084561630475322329775606533642353215905433492828081484934502648197735795450230740798354408177269142215996639379558237668678736039855649454876865028991437744429055783 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (54047084561630475322329775606533642353215905433492828081484934502648197735795450230740798354408177269142215996639379558237668678736039855649454876865028991437744429055783 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G024082P07AtanSeries.lo) = q11EdgeS003G024082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (54047084561812366713537544645688900559448488845454785564247671397496163381061666391985127422482847587417367650876498331021724450250287248792434341894807182661973171257561 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (54047084561812366713537544645688900559448488845454785564247671397496163381061666391985127422482847587417367650876498331021724450250287248792434341894807182661973171257561 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G024082P07AtanSeries.hi) = q11EdgeS003G024082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G024082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8aa4239aa5842759 : q11EdgeS003G024082P07AtanPositive.lo = N3.frac (260099141817046369858361443905002810282150806048370173174464653996826443419403579547259202380304252991557741208686396287172573719505193645943673676478333878311943383269159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G024082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d4faead3f792be25 : q11EdgeS003G024082P07AtanPositive.hi = N3.frac (260099141817228261250569171439795287119939542684979477688284781848732852623713000865810730523757670633269829313856812808158545253596250008532523037077701693085482994647257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G024082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P07AtanPositive_exact : atanP q11EdgeS003G024082P07AtanMagnitude = q11EdgeS003G024082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G024082P07AtanMagnitude q11EdgeS003G024082P07AtanReduced q11EdgeS003G024082P07AtanShifted q11EdgeS003G024082P07AtanPositive
    q11EdgeS003G024082P07AtanReduced_exact q11EdgeS003G024082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P07AtanMagnitude = N3.frac (782588602260909809147) (216795578106250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (216795578106250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216795578106249999999 rfl
  have hInt7 : (1 : Int) * 216795578106250000000 < (782588602260909809147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 565793024154659809146 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G024082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G024082P07AtanShifted.lo = N3.frac (54047084561630475322329775606533642353215905433492828081484934502648197735795450230740798354408177269142215996639379558237668678736039855649454876865028991437744429055783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef8b89ad110ed65e
  have hBridge24 : q11EdgeS003G024082P07AtanShifted.hi = N3.frac (54047084561812366713537544645688900559448488845454785564247671397496163381061666391985127422482847587417367650876498331021724450250287248792434341894807182661973171257561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a1fb84312b405334
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (54047084561812366713537544645688900559448488845454785564247671397496163381061666391985127422482847587417367650876498331021724450250287248792434341894807182661973171257561 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (260099141817046369858361443905002810282150806048370173174464653996826443419403579547259202380304252991557741208686396287172573719505193645943673676478333878311943383269159 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G024082P07AtanShifted.hi) = N3.frac (260099141817046369858361443905002810282150806048370173174464653996826443419403579547259202380304252991557741208686396287172573719505193645943673676478333878311943383269159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (54047084561630475322329775606533642353215905433492828081484934502648197735795450230740798354408177269142215996639379558237668678736039855649454876865028991437744429055783 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (260099141817228261250569171439795287119939542684979477688284781848732852623713000865810730523757670633269829313856812808158545253596250008532523037077701693085482994647257 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G024082P07AtanShifted.lo) = N3.frac (260099141817228261250569171439795287119939542684979477688284781848732852623713000865810730523757670633269829313856812808158545253596250008532523037077701693085482994647257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G024082P07AtanPositive.lo = N3.frac (260099141817046369858361443905002810282150806048370173174464653996826443419403579547259202380304252991557741208686396287172573719505193645943673676478333878311943383269159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8aa4239aa5842759
  have hBridge46 : q11EdgeS003G024082P07AtanPositive.hi = N3.frac (260099141817228261250569171439795287119939542684979477688284781848732852623713000865810730523757670633269829313856812808158545253596250008532523037077701693085482994647257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d4faead3f792be25
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (260099141817046369858361443905002810282150806048370173174464653996826443419403579547259202380304252991557741208686396287172573719505193645943673676478333878311943383269159 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (260099141817046369858361443905002810282150806048370173174464653996826443419403579547259202380304252991557741208686396287172573719505193645943673676478333878311943383269159 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G024082P07AtanShifted.hi) = q11EdgeS003G024082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (260099141817228261250569171439795287119939542684979477688284781848732852623713000865810730523757670633269829313856812808158545253596250008532523037077701693085482994647257 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (260099141817228261250569171439795287119939542684979477688284781848732852623713000865810730523757670633269829313856812808158545253596250008532523037077701693085482994647257 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G024082P07AtanShifted.lo) = q11EdgeS003G024082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G024082P07AtanValue_exact : atanI q11EdgeS003G024082P07AtanArgument = q11EdgeS003G024082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G024082P07AtanArgument q11EdgeS003G024082P07AtanMagnitude q11EdgeS003G024082P07AtanPositive q11EdgeS003G024082P07AtanValue
    q11EdgeS003G024082P07AtanMagnitude_exact q11EdgeS003G024082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P07AtanArgument = N3.frac (782588602260909809147) (216795578106250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (216795578106250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216795578106249999999 rfl
  have hInt7 : (0 : Int) * 216795578106250000000 ≤ (782588602260909809147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 782588602260909809147 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G024082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G024082P07AtanPositive.lo = N3.frac (260099141817046369858361443905002810282150806048370173174464653996826443419403579547259202380304252991557741208686396287172573719505193645943673676478333878311943383269159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8aa4239aa5842759
  have hBridge10 : q11EdgeS003G024082P07AtanPositive.hi = N3.frac (260099141817228261250569171439795287119939542684979477688284781848732852623713000865810730523757670633269829313856812808158545253596250008532523037077701693085482994647257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d4faead3f792be25
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1429969503985 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (260099141817046369858361443905002810282150806048370173174464653996826443419403579547259202380304252991557741208686396287172573719505193645943673676478333878311943383269159 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13261893168154687422331733722195209936561142636612957593395124429605989935590294752928745561187894514023791894600304058549699575433106707748104212131972440225656428560384 rfl
  have hInt13 : (260099141817046369858361443905002810282150806048370173174464653996826443419403579547259202380304252991557741208686396287172573719505193645943673676478333878311943383269159 : Int) * 1099511627776 < ((1429969503985 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 186729805959289038888898911207274196274917048775075754215245907031833825140159169934458544625471655126359360620761489830624279538484818002114069623132027559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS003G024082P07AtanPositive.lo) = N3.frac (1429969503985) 1099511627776 := root129_rdn_cert (1429969503985 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1429969503987 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (260099141817228261250569171439795287119939542684979477688284781848732852623713000865810730523757670633269829313856812808158545253596250008532523037077701693085482994647257 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13261894765472305216672971068596731441946750562557308306804342005566962793027765606283924643741492925492790248446936078632978294942611897353635395066571359772639003410431 rfl
  have hInt17 : (260099141817228261250569171439795287119939542684979477688284781848732852623713000865810730523757670633269829313856812808158545253596250008532523037077701693085482994647257 : Int) * 1099511627776 ≤ (1429969503987 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 186729804361971421094557673860872674769531440849131403501836689455872852282721699081103365542918056714890362266914857810541000818975312812508538440197428640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS003G024082P07AtanPositive.hi) = N3.frac (1429969503987) 1099511627776 := root129_rup_cert (1429969503987 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G024082P07AtanValue.lo = N3.frac (1429969503985) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G024082P07AtanValue.hi = N3.frac (1429969503987) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1429969503985 : Int) * 1099511627776 = (1429969503985 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G024082P07AtanPositive.lo) = q11EdgeS003G024082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1429969503987 : Int) * 1099511627776 = (1429969503987 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G024082P07AtanPositive.hi) = q11EdgeS003G024082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G024082P07 : EV := ⟨⟨((-269560751341 : Rat) / 549755813888), ((-269560751339 : Rat) / 549755813888)⟩, ⟨((525875914799 : Rat) / 2199023255552), ((525875914803 : Rat) / 2199023255552)⟩, ⟨((1429969503985 : Rat) / 1099511627776), ((1429969503987 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G024082P07AtU_exact : edge q11EdgeS003G024082P07U q11EdgeS003G024082Y = q11EdgeS003G024082P07 := by
  refine q11Edge082_exact q11EdgeS003G024082P07U q11EdgeS003G024082Y q11EdgeS003G024082P07LogArgument q11EdgeS003G024082P07AtanArgument q11EdgeS003G024082P07LogValue q11EdgeS003G024082P07AtanValue q11EdgeS003G024082P07
    q11EdgeS003G024082P07LogArgument_exact q11EdgeS003G024082P07AtanArgument_exact q11EdgeS003G024082P07LogValue_exact q11EdgeS003G024082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P07U = N3.frac (782588602260909809147) (639340023321118405625) := rfl
  have hBridge5 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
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
  have hInt17 : 0 < (639340023321118405625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 639340023321118405624 rfl
  have hInt18 : (0 : Int) * 639340023321118405625 ≤ (782588602260909809147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 782588602260909809147 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G024082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1022944037313789449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1022944037313789448 rfl
  have hInt22 : (0 : Int) * 1022944037313789449 ≤ (346872924970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346872924970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G024082P07LogValue.lo = N3.frac (525875914799) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G024082P07LogValue.hi = N3.frac (525875914803) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (525875914799 : Int) * (2199023255552 : Int) = (525875914799 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P07LogValue.lo) = N3.frac (525875914799) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (525875914803 : Int) * (2199023255552 : Int) = (525875914803 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P07LogValue.hi) = N3.frac (525875914803) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G024082P07AtanValue.lo = N3.frac (1429969503985) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G024082P07AtanValue.hi = N3.frac (1429969503987) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((525875914799 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1673147340753 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1673147340753) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (639340023321118405625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1405923579488297399451155169280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (782588602260909809147 : Int) * (-1673147340753 : Int) * (1405923579488297399451155169280000 : Int) = (-1309386038776448450656675805267691 : Int) * 639340023321118405625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1309386038776448450656675805267691) (1405923579488297399451155169280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (346872924970000000 : Int) * (1429969503985 : Int) * (8787022371801858746569719808 : Int) = (3875138316134195476605078125 : Int) * 1022944037313789449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G024082Y * q11EdgeS003G024082P07AtanValue.lo) = N3.frac (3875138316134195476605078125) (8787022371801858746569719808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1405923579488297399451155169280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1405923579488297399451155169280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1309386038776448450656675805267691 : Int) * 8787022371801858746569719808 + (3875138316134195476605078125 : Int) * 1405923579488297399451155169280000) * (1405923579488297399451155169280000 : Int) = (-689363908194977174399863305267691 : Int) * 1405923579488297399451155169280000 * 8787022371801858746569719808 := rfl
  have hBridge57 : ((q11EdgeS003G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P07AtanValue.lo)) = N3.frac (-689363908194977174399863305267691) (1405923579488297399451155169280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((525875914803 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1673147340749 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1673147340749) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (639340023321118405625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1405923579488297399451155169280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (782588602260909809147 : Int) * (-1673147340749 : Int) * (1405923579488297399451155169280000 : Int) = (-1309386038773318096247632166031103 : Int) * 639340023321118405625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1309386038773318096247632166031103) (1405923579488297399451155169280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (346872924970000000 : Int) * (1429969503987 : Int) * (8787022371801858746569719808 : Int) = (3875138316139615366057734375 : Int) * 1022944037313789449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G024082Y * q11EdgeS003G024082P07AtanValue.hi) = N3.frac (3875138316139615366057734375) (8787022371801858746569719808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1405923579488297399451155169280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1405923579488297399451155169280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1309386038773318096247632166031103 : Int) * 8787022371801858746569719808 + (3875138316139615366057734375 : Int) * 1405923579488297399451155169280000) * (1405923579488297399451155169280000 : Int) = (-689363908190979637678394666031103 : Int) * 1405923579488297399451155169280000 * 8787022371801858746569719808 := rfl
  have hBridge77 : ((q11EdgeS003G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P07AtanValue.hi)) = N3.frac (-689363908190979637678394666031103) (1405923579488297399451155169280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1405923579488297399451155169280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-539121502682 : Int) * 1405923579488297399451155169280000 ≤ (-689363908194977174399863305267691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 302787614260838236215157177974784 rfl
  have hInt80 : (-689363908194977174399863305267691 : Int) * 1099511627776 < ((-539121502682 : Int)+1) * 1405923579488297399451155169280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1103135965227459163235997991305215 rfl
  have hBridge81 : (rdn ((q11EdgeS003G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P07AtanValue.lo))) = N3.frac (-539121502682) 1099511627776 := root129_rdn_cert (-539121502682 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1405923579488297399451155169280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-539121502678 : Int)-1) * 1405923579488297399451155169280000 < (-689363908190979637678394666031103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 480354983512263890218265526403071 rfl
  have hInt84 : (-689363908190979637678394666031103 : Int) * 1099511627776 ≤ (-539121502678 : Int) * 1405923579488297399451155169280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 925568595976033509232889642876928 rfl
  have hBridge85 : (rup ((q11EdgeS003G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P07AtanValue.hi))) = N3.frac (-539121502678) 1099511627776 := root129_rup_cert (-539121502678 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G024082P07.g.lo = N3.frac (-269560751341) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-539121502682 : Int) * 549755813888 = (-269560751341 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P07AtanValue.lo))) = q11EdgeS003G024082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G024082P07.g.hi = N3.frac (-269560751339) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-539121502678 : Int) * 549755813888 = (-269560751339 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P07AtanValue.hi))) = q11EdgeS003G024082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G024082P07.l.lo = N3.frac (525875914799) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (525875914799 : Int) * 2199023255552 = (525875914799 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P07LogValue.lo) = q11EdgeS003G024082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G024082P07.l.hi = N3.frac (525875914803) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (525875914803 : Int) * 2199023255552 = (525875914803 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P07LogValue.hi) = q11EdgeS003G024082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G024082P07.a.lo = N3.frac (1429969503985) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1429969503985 : Int) * 1099511627776 = (1429969503985 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G024082P07AtanValue.lo = q11EdgeS003G024082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G024082P07.a.hi = N3.frac (1429969503987) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1429969503987 : Int) * 1099511627776 = (1429969503987 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G024082P07AtanValue.hi = q11EdgeS003G024082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G024082P07_exact : edge (q11EdgeS003G024082X - pinnedEdge 7) q11EdgeS003G024082Y = q11EdgeS003G024082P07 := by
  rw [q11EdgeS003G024082P07U_exact]
  exact q11EdgeS003G024082P07AtU_exact

end Li2Lean.P0.Q11Data
end
