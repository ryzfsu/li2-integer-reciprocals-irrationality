/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G035.Coordinates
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
def q11EdgeS003G035082P07U : Rat := ((761829898154134849003 : Rat) / 655618806340860375625)
def q11EdgeS003G035082P07LogArgument : Rat := ((680739845179105661496573397565177610094009 : Rat) / 429836019227814581076133803171216094140625)
def q11EdgeS003G035082P07AtanArgument : Rat := ((761829898154134849003 : Rat) / 316788654243750000000)
theorem q11EdgeS003G035082P07U_exact : q11EdgeS003G035082X - pinnedEdge 7 = q11EdgeS003G035082P07U := by
  have hBridge1 : q11EdgeS003G035082X = N3.frac (11995208442300822172649) (5244950450726883005000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (655618806340860375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11995208442300822172649 : Int) * 32 - (36 : Int) * 5244950450726883005000) * (655618806340860375625 : Int) = (761829898154134849003 : Int) * 5244950450726883005000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G035082X - pinnedEdge 7) = N3.frac (761829898154134849003) (655618806340860375625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G035082P07U = N3.frac (761829898154134849003) (655618806340860375625) := rfl
  have hInt9 : (655618806340860375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (655618806340860375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (761829898154134849003 : Int) * 655618806340860375625 = (761829898154134849003 : Int) * 655618806340860375625 := rfl
  have hBridge12 : (q11EdgeS003G035082X - pinnedEdge 7) = q11EdgeS003G035082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G035082P07LogArgument_exact : q11EdgeS003G035082P07U ^ 2 + q11EdgeS003G035082Y ^ 2 = q11EdgeS003G035082P07LogArgument := by
  have hBridge1 : q11EdgeS003G035082P07U = N3.frac (761829898154134849003) (655618806340860375625) := rfl
  have hInt2 : (655618806340860375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (655618806340860375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (429836019227814581076133803171216094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (761829898154134849003 : Int) * (761829898154134849003 : Int) * (429836019227814581076133803171216094140625 : Int) = (580384793721539476612159335065177610094009 : Int) * 655618806340860375625 * 655618806340860375625 := rfl
  have hBridge6 : (q11EdgeS003G035082P07U * q11EdgeS003G035082P07U) = N3.frac (580384793721539476612159335065177610094009) (429836019227814581076133803171216094140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P07U ^ 2) = (q11EdgeS003G035082P07U * q11EdgeS003G035082P07U) := pow_two q11EdgeS003G035082P07U
  have hBridge8 : (q11EdgeS003G035082P07U ^ 2) = N3.frac (580384793721539476612159335065177610094009) (429836019227814581076133803171216094140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082Y = N3.frac (506861846790000000) (1048990090145376601) := rfl
  have hInt10 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100380209223205327554902536118313201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (506861846790000000 : Int) * (506861846790000000 : Int) * (1100380209223205327554902536118313201 : Int) = (256908931731369433304100000000000000 : Int) * 1048990090145376601 * 1048990090145376601 := rfl
  have hBridge14 : (q11EdgeS003G035082Y * q11EdgeS003G035082Y) = N3.frac (256908931731369433304100000000000000) (1100380209223205327554902536118313201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G035082Y ^ 2) = (q11EdgeS003G035082Y * q11EdgeS003G035082Y) := pow_two q11EdgeS003G035082Y
  have hBridge16 : (q11EdgeS003G035082Y ^ 2) = N3.frac (256908931731369433304100000000000000) (1100380209223205327554902536118313201) := hBridge15.trans hBridge14
  have hInt17 : (429836019227814581076133803171216094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1100380209223205327554902536118313201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (429836019227814581076133803171216094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((580384793721539476612159335065177610094009 : Int) * 1100380209223205327554902536118313201 + (256908931731369433304100000000000000 : Int) * 429836019227814581076133803171216094140625) * (429836019227814581076133803171216094140625 : Int) = (680739845179105661496573397565177610094009 : Int) * 429836019227814581076133803171216094140625 * 1100380209223205327554902536118313201 := rfl
  have hBridge21 : ((q11EdgeS003G035082P07U ^ 2) + (q11EdgeS003G035082Y ^ 2)) = N3.frac (680739845179105661496573397565177610094009) (429836019227814581076133803171216094140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G035082P07LogArgument = N3.frac (680739845179105661496573397565177610094009) (429836019227814581076133803171216094140625) := rfl
  have hInt23 : (429836019227814581076133803171216094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (429836019227814581076133803171216094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (680739845179105661496573397565177610094009 : Int) * 429836019227814581076133803171216094140625 = (680739845179105661496573397565177610094009 : Int) * 429836019227814581076133803171216094140625 := rfl
  have hBridge26 : ((q11EdgeS003G035082P07U ^ 2) + (q11EdgeS003G035082Y ^ 2)) = q11EdgeS003G035082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G035082P07AtanArgument_exact : q11EdgeS003G035082P07U / q11EdgeS003G035082Y = q11EdgeS003G035082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G035082P07U = N3.frac (761829898154134849003) (655618806340860375625) := rfl
  have hBridge2 : q11EdgeS003G035082Y = N3.frac (506861846790000000) (1048990090145376601) := rfl
  have hInt3 : (655618806340860375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (316788654243750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (506861846790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (761829898154134849003 : Int) * 1048990090145376601 * (316788654243750000000 : Int) = (761829898154134849003 : Int) * 655618806340860375625 * (506861846790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G035082P07U / q11EdgeS003G035082Y) = N3.frac (761829898154134849003) (316788654243750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G035082P07AtanArgument = N3.frac (761829898154134849003) (316788654243750000000) := rfl
  have hInt10 : (316788654243750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (316788654243750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (761829898154134849003 : Int) * 316788654243750000000 = (761829898154134849003 : Int) * 316788654243750000000 := rfl
  have hBridge13 : (q11EdgeS003G035082P07U / q11EdgeS003G035082Y) = q11EdgeS003G035082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G035082P07LogK : Int := 1
def q11EdgeS003G035082P07LogDown : Rat := ((217664801745 : Rat) / 274877906944)
def q11EdgeS003G035082P07LogUp : Rat := ((870659206981 : Rat) / 1099511627776)
def q11EdgeS003G035082P07LogY : Rat := ((-57213105199 : Rat) / 492542708689)
theorem q11EdgeS003G035082P07LogK_exact : logRed q11EdgeS003G035082P07LogArgument = q11EdgeS003G035082P07LogK := by
  have hBridge1 : q11EdgeS003G035082P07LogArgument = N3.frac (680739845179105661496573397565177610094009) (429836019227814581076133803171216094140625) := rfl
  have hInt2 : (429836019227814581076133803171216094140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (126851928646258608541916382368121836011764 : Int) * 680739845179105661496573397565177610094009 + (-200897920147444805186480641045224562361315 : Int) * 429836019227814581076133803171216094140625 = 1 := rfl
  have hBridge4 : q11EdgeS003G035082P07LogArgument.num = (680739845179105661496573397565177610094009 : Int) ∧ q11EdgeS003G035082P07LogArgument.den = (429836019227814581076133803171216094140625 : Nat) := N3.canonical hInt2 (126851928646258608541916382368121836011764) (-200897920147444805186480641045224562361315) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 680739845179105661496573397565177610094009 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (680739845179105661496573397565177610094009 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 680739845179105661496573397565177610094009 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 429836019227814581076133803171216094140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (429836019227814581076133803171216094140625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 429836019227814581076133803171216094140625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (429836019227814581076133803171216094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (429836019227814581076133803171216094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (680739845179105661496573397565177610094009 : Int) * 1 * (429836019227814581076133803171216094140625 : Int) = (680739845179105661496573397565177610094009 : Int) * 429836019227814581076133803171216094140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G035082P07LogArgument / pow2z (0 : Int)) = N3.frac (680739845179105661496573397565177610094009) (429836019227814581076133803171216094140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (429836019227814581076133803171216094140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 429836019227814581076133803171216094140624 rfl
  have hInt41 : (4 : Int) * 429836019227814581076133803171216094140625 < (680739845179105661496573397565177610094009 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322875458626058660185184980010668453719526 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G035082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G035082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G035082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 680739845179105661496573397565177610094009 : Int) - (Nat.log2 429836019227814581076133803171216094140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G035082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G035082P07LogDown_exact : rdn (q11EdgeS003G035082P07LogArgument / pow2z q11EdgeS003G035082P07LogK) = q11EdgeS003G035082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G035082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G035082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G035082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P07LogArgument = N3.frac (680739845179105661496573397565177610094009) (429836019227814581076133803171216094140625) := rfl
  have hInt10 : (429836019227814581076133803171216094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (859672038455629162152267606342432188281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (680739845179105661496573397565177610094009 : Int) * 1 * (859672038455629162152267606342432188281250 : Int) = (680739845179105661496573397565177610094009 : Int) * 429836019227814581076133803171216094140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P07LogArgument / pow2z q11EdgeS003G035082P07LogK) = N3.frac (680739845179105661496573397565177610094009) (859672038455629162152267606342432188281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (859672038455629162152267606342432188281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (870659206980 : Int) * 859672038455629162152267606342432188281250 ≤ (680739845179105661496573397565177610094009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202541899539520456302401755634109772468984 rfl
  have hInt18 : (680739845179105661496573397565177610094009 : Int) * 1099511627776 < ((870659206980 : Int)+1) * 859672038455629162152267606342432188281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 657130138916108705849865850708322415812265 rfl
  have hBridge19 : (rdn (q11EdgeS003G035082P07LogArgument / pow2z q11EdgeS003G035082P07LogK)) = N3.frac (870659206980) 1099511627776 := root129_rdn_cert (870659206980 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G035082P07LogDown = N3.frac (217664801745) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (870659206980 : Int) * 274877906944 = (217664801745 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G035082P07LogArgument / pow2z q11EdgeS003G035082P07LogK)) = q11EdgeS003G035082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G035082P07LogUp_exact : rup (q11EdgeS003G035082P07LogArgument / pow2z q11EdgeS003G035082P07LogK) = q11EdgeS003G035082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G035082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G035082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G035082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P07LogArgument = N3.frac (680739845179105661496573397565177610094009) (429836019227814581076133803171216094140625) := rfl
  have hInt10 : (429836019227814581076133803171216094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (859672038455629162152267606342432188281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (680739845179105661496573397565177610094009 : Int) * 1 * (859672038455629162152267606342432188281250 : Int) = (680739845179105661496573397565177610094009 : Int) * 429836019227814581076133803171216094140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P07LogArgument / pow2z q11EdgeS003G035082P07LogK) = N3.frac (680739845179105661496573397565177610094009) (859672038455629162152267606342432188281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (859672038455629162152267606342432188281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((870659206981 : Int)-1) * 859672038455629162152267606342432188281250 < (680739845179105661496573397565177610094009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202541899539520456302401755634109772468983 rfl
  have hInt18 : (680739845179105661496573397565177610094009 : Int) * 1099511627776 ≤ (870659206981 : Int) * 859672038455629162152267606342432188281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 657130138916108705849865850708322415812266 rfl
  have hBridge19 : (rup (q11EdgeS003G035082P07LogArgument / pow2z q11EdgeS003G035082P07LogK)) = N3.frac (870659206981) 1099511627776 := root129_rup_cert (870659206981 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G035082P07LogUp = N3.frac (870659206981) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (870659206981 : Int) * 1099511627776 = (870659206981 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G035082P07LogArgument / pow2z q11EdgeS003G035082P07LogK)) = q11EdgeS003G035082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G035082P07LogY_exact : logCoordinate q11EdgeS003G035082P07LogDown = q11EdgeS003G035082P07LogY := by
  have hBridge1 : q11EdgeS003G035082P07LogDown = N3.frac (217664801745) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((217664801745 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-57213105199 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G035082P07LogDown - (1 : Rat)) = N3.frac (-57213105199) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((217664801745 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (492542708689 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G035082P07LogDown + (1 : Rat)) = N3.frac (492542708689) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-57213105199 : Int) * 274877906944 * (492542708689 : Int) = (-57213105199 : Int) * 274877906944 * (492542708689 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G035082P07LogDown - (1 : Rat)) / (q11EdgeS003G035082P07LogDown + (1 : Rat))) = N3.frac (-57213105199) (492542708689) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G035082P07LogDown = ((q11EdgeS003G035082P07LogDown - (1 : Rat)) / (q11EdgeS003G035082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G035082P07LogDown = N3.frac (-57213105199) (492542708689) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G035082P07LogY = N3.frac (-57213105199) (492542708689) := rfl
  have hInt23 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-57213105199 : Int) * 492542708689 = (-57213105199 : Int) * 492542708689 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G035082P07LogDown = q11EdgeS003G035082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G035082P07LogH0 : Rat := ((2924872823419508292497565071731531131700966628024280453267043295126726998419192833027019719658080996327839980153239562988 : Rat) / 2911670209907092731371726319876051993696206927978309694854109603674705307503920862533234717233206277882120884278704087465)
def q11EdgeS003G035082P07LogH1 : Rat := ((4033377500100004551771664971437567098244887512538011744896126494579271854681322941989598305274723 : Rat) / 12002021330217638959952072915462790973543641660736745307312423039888844183371672193560491774278665)
def q11EdgeS003G035082P07LogH2 : Rat := ((9990935646860262168302274566358421321177262422229220957178552380304022368 : Rat) / 49472813068206501213864871926945855315614196254965817474536359866725685865)
def q11EdgeS003G035082P07LogH3 : Rat := ((5888361776798431127625238631221576281862226462639 : Rat) / 40785783753265852373606667719814879411003360237813)
def q11EdgeS003G035082P07LogH4 : Rat := ((2698041573368274844552340 : Rat) / 24017233668387014493773379)
def q11EdgeS003G035082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G035082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G035082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G035082P07LogP1 : Rat := ((3273339406511840829601 : Rat) / 242598319882697116098721)
def q11EdgeS003G035082P07LogP2 : Rat := ((10714750870223290350527350148858639917819201 : Rat) / 58853944809907434882549304068996939987017835841)
def q11EdgeS003G035082P07LogP3 : Rat := ((35073016254458935297743853744144768954594209315547720302566968801 : Rat) / 14277868129352525602847004885121458965545222584405719328870522328059361)
def q11EdgeS003G035082P07LogP4 : Rat := ((114805886210950757855200918513194110031840518629958610936239289477656060246963724278401 : Rat) / 3463786819687630291472459715862277337242032225320850016540381829693750125071189666251224177281)
def q11EdgeS003G035082P07LogP5 : Rat := ((375798631433819484454284251008198916858653957081964780907098731046551047762390718362760057545815392925748001 : Rat) / 840308862888049850323730539646768252148977468392008569943465975086495038240669801596893136286639618436398523601357601)
def q11EdgeS003G035082P07LogP6 : Rat := ((1230116469185540682830819645401491717434655184091991155496377004081824784840102726421968139301442628383581214480138049425307377601 : Rat) / 203857518319180588780215799725428614735045068897508734420885097383188753165393136631332614933803603035330318072273936101708705735828339728321)
theorem q11EdgeS003G035082P07LogH6_exact : hsum (q11EdgeS003G035082P07LogY ^ 2) 6 0 = q11EdgeS003G035082P07LogH6 := by
  have hBridge1 : q11EdgeS003G035082P07LogY = N3.frac (-57213105199) (492542708689) := rfl
  have hInt2 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57213105199 : Int) * (-57213105199 : Int) * (242598319882697116098721 : Int) = (3273339406511840829601 : Int) * 492542708689 * 492542708689 := rfl
  have hBridge6 : (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogY) = N3.frac (3273339406511840829601) (242598319882697116098721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P07LogY ^ 2) = (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogY) := pow_two q11EdgeS003G035082P07LogY
  have hBridge8 : (q11EdgeS003G035082P07LogY ^ 2) = N3.frac (3273339406511840829601) (242598319882697116098721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G035082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G035082P07LogH5_exact : hsum (q11EdgeS003G035082P07LogY ^ 2) 5 1 = q11EdgeS003G035082P07LogH5 := by
  have hBridge1 : q11EdgeS003G035082P07LogY = N3.frac (-57213105199) (492542708689) := rfl
  have hInt2 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57213105199 : Int) * (-57213105199 : Int) * (242598319882697116098721 : Int) = (3273339406511840829601 : Int) * 492542708689 * 492542708689 := rfl
  have hBridge6 : (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogY) = N3.frac (3273339406511840829601) (242598319882697116098721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P07LogY ^ 2) = (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogY) := pow_two q11EdgeS003G035082P07LogY
  have hBridge8 : (q11EdgeS003G035082P07LogY ^ 2) = N3.frac (3273339406511840829601) (242598319882697116098721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3273339406511840829601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 242598319882697116098721 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G035082P07LogY ^ 2) * q11EdgeS003G035082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G035082P07LogY ^ 2) * q11EdgeS003G035082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G035082P07LogY ^ 2) * q11EdgeS003G035082P07LogH6)) = q11EdgeS003G035082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P07LogY ^ 2) 5 0 q11EdgeS003G035082P07LogH6 q11EdgeS003G035082P07LogH5 q11EdgeS003G035082P07LogH6_exact hBridge32
theorem q11EdgeS003G035082P07LogH4_exact : hsum (q11EdgeS003G035082P07LogY ^ 2) 4 2 = q11EdgeS003G035082P07LogH4 := by
  have hBridge1 : q11EdgeS003G035082P07LogY = N3.frac (-57213105199) (492542708689) := rfl
  have hInt2 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57213105199 : Int) * (-57213105199 : Int) * (242598319882697116098721 : Int) = (3273339406511840829601 : Int) * 492542708689 * 492542708689 := rfl
  have hBridge6 : (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogY) = N3.frac (3273339406511840829601) (242598319882697116098721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P07LogY ^ 2) = (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogY) := pow_two q11EdgeS003G035082P07LogY
  have hBridge8 : (q11EdgeS003G035082P07LogY ^ 2) = N3.frac (3273339406511840829601) (242598319882697116098721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P07LogH4 = N3.frac (2698041573368274844552340) (24017233668387014493773379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2668581518709668277085931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3273339406511840829601 : Int) * (1 : Int) * (2668581518709668277085931 : Int) = (3273339406511840829601 : Int) * 242598319882697116098721 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G035082P07LogY ^ 2) * q11EdgeS003G035082P07LogH5) = N3.frac (3273339406511840829601) (2668581518709668277085931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2668581518709668277085931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24017233668387014493773379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2668581518709668277085931 + (3273339406511840829601 : Int) * 9) * (24017233668387014493773379 : Int) = (2698041573368274844552340 : Int) * 9 * 2668581518709668277085931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G035082P07LogY ^ 2) * q11EdgeS003G035082P07LogH5)) = N3.frac (2698041573368274844552340) (24017233668387014493773379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24017233668387014493773379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24017233668387014493773379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2698041573368274844552340 : Int) * 24017233668387014493773379 = (2698041573368274844552340 : Int) * 24017233668387014493773379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G035082P07LogY ^ 2) * q11EdgeS003G035082P07LogH5)) = q11EdgeS003G035082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P07LogY ^ 2) 4 1 q11EdgeS003G035082P07LogH5 q11EdgeS003G035082P07LogH4 q11EdgeS003G035082P07LogH5_exact hBridge32
theorem q11EdgeS003G035082P07LogH3_exact : hsum (q11EdgeS003G035082P07LogY ^ 2) 3 3 = q11EdgeS003G035082P07LogH3 := by
  have hBridge1 : q11EdgeS003G035082P07LogY = N3.frac (-57213105199) (492542708689) := rfl
  have hInt2 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57213105199 : Int) * (-57213105199 : Int) * (242598319882697116098721 : Int) = (3273339406511840829601 : Int) * 492542708689 * 492542708689 := rfl
  have hBridge6 : (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogY) = N3.frac (3273339406511840829601) (242598319882697116098721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P07LogY ^ 2) = (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogY) := pow_two q11EdgeS003G035082P07LogY
  have hBridge8 : (q11EdgeS003G035082P07LogY ^ 2) = N3.frac (3273339406511840829601) (242598319882697116098721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P07LogH3 = N3.frac (5888361776798431127625238631221576281862226462639) (40785783753265852373606667719814879411003360237813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P07LogH4 = N3.frac (2698041573368274844552340) (24017233668387014493773379) := rfl
  have hInt19 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24017233668387014493773379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5826540536180836053372381102830697058714765748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3273339406511840829601 : Int) * (2698041573368274844552340 : Int) * (5826540536180836053372381102830697058714765748259 : Int) = (8831605802513582036122504055839889021065816340 : Int) * 242598319882697116098721 * 24017233668387014493773379 := rfl
  have hBridge23 : ((q11EdgeS003G035082P07LogY ^ 2) * q11EdgeS003G035082P07LogH4) = N3.frac (8831605802513582036122504055839889021065816340) (5826540536180836053372381102830697058714765748259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5826540536180836053372381102830697058714765748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40785783753265852373606667719814879411003360237813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5826540536180836053372381102830697058714765748259 + (8831605802513582036122504055839889021065816340 : Int) * 7) * (40785783753265852373606667719814879411003360237813 : Int) = (5888361776798431127625238631221576281862226462639 : Int) * 7 * 5826540536180836053372381102830697058714765748259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G035082P07LogY ^ 2) * q11EdgeS003G035082P07LogH4)) = N3.frac (5888361776798431127625238631221576281862226462639) (40785783753265852373606667719814879411003360237813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40785783753265852373606667719814879411003360237813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40785783753265852373606667719814879411003360237813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5888361776798431127625238631221576281862226462639 : Int) * 40785783753265852373606667719814879411003360237813 = (5888361776798431127625238631221576281862226462639 : Int) * 40785783753265852373606667719814879411003360237813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G035082P07LogY ^ 2) * q11EdgeS003G035082P07LogH4)) = q11EdgeS003G035082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P07LogY ^ 2) 3 2 q11EdgeS003G035082P07LogH4 q11EdgeS003G035082P07LogH3 q11EdgeS003G035082P07LogH4_exact hBridge32
theorem q11EdgeS003G035082P07LogH2_exact : hsum (q11EdgeS003G035082P07LogY ^ 2) 2 4 = q11EdgeS003G035082P07LogH2 := by
  have hBridge1 : q11EdgeS003G035082P07LogY = N3.frac (-57213105199) (492542708689) := rfl
  have hInt2 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57213105199 : Int) * (-57213105199 : Int) * (242598319882697116098721 : Int) = (3273339406511840829601 : Int) * 492542708689 * 492542708689 := rfl
  have hBridge6 : (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogY) = N3.frac (3273339406511840829601) (242598319882697116098721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P07LogY ^ 2) = (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogY) := pow_two q11EdgeS003G035082P07LogY
  have hBridge8 : (q11EdgeS003G035082P07LogY ^ 2) = N3.frac (3273339406511840829601) (242598319882697116098721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P07LogH2 = N3.frac (9990935646860262168302274566358421321177262422229220957178552380304022368) (49472813068206501213864871926945855315614196254965817474536359866725685865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P07LogH3 = N3.frac (5888361776798431127625238631221576281862226462639) (40785783753265852373606667719814879411003360237813) := rfl
  have hInt19 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40785783753265852373606667719814879411003360237813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9894562613641300242772974385389171063122839250993163494907271973345137173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3273339406511840829601 : Int) * (5888361776798431127625238631221576281862226462639 : Int) * (9894562613641300242772974385389171063122839250993163494907271973345137173 : Int) = (19274606643792385105860036193850051610884634247211492454256081391777039 : Int) * 242598319882697116098721 * 40785783753265852373606667719814879411003360237813 := rfl
  have hBridge23 : ((q11EdgeS003G035082P07LogY ^ 2) * q11EdgeS003G035082P07LogH3) = N3.frac (19274606643792385105860036193850051610884634247211492454256081391777039) (9894562613641300242772974385389171063122839250993163494907271973345137173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9894562613641300242772974385389171063122839250993163494907271973345137173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49472813068206501213864871926945855315614196254965817474536359866725685865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9894562613641300242772974385389171063122839250993163494907271973345137173 + (19274606643792385105860036193850051610884634247211492454256081391777039 : Int) * 5) * (49472813068206501213864871926945855315614196254965817474536359866725685865 : Int) = (9990935646860262168302274566358421321177262422229220957178552380304022368 : Int) * 5 * 9894562613641300242772974385389171063122839250993163494907271973345137173 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G035082P07LogY ^ 2) * q11EdgeS003G035082P07LogH3)) = N3.frac (9990935646860262168302274566358421321177262422229220957178552380304022368) (49472813068206501213864871926945855315614196254965817474536359866725685865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49472813068206501213864871926945855315614196254965817474536359866725685865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49472813068206501213864871926945855315614196254965817474536359866725685865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9990935646860262168302274566358421321177262422229220957178552380304022368 : Int) * 49472813068206501213864871926945855315614196254965817474536359866725685865 = (9990935646860262168302274566358421321177262422229220957178552380304022368 : Int) * 49472813068206501213864871926945855315614196254965817474536359866725685865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G035082P07LogY ^ 2) * q11EdgeS003G035082P07LogH3)) = q11EdgeS003G035082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P07LogY ^ 2) 2 3 q11EdgeS003G035082P07LogH3 q11EdgeS003G035082P07LogH2 q11EdgeS003G035082P07LogH3_exact hBridge32
theorem q11EdgeS003G035082P07LogH1_exact : hsum (q11EdgeS003G035082P07LogY ^ 2) 1 5 = q11EdgeS003G035082P07LogH1 := by
  have hBridge1 : q11EdgeS003G035082P07LogY = N3.frac (-57213105199) (492542708689) := rfl
  have hInt2 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57213105199 : Int) * (-57213105199 : Int) * (242598319882697116098721 : Int) = (3273339406511840829601 : Int) * 492542708689 * 492542708689 := rfl
  have hBridge6 : (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogY) = N3.frac (3273339406511840829601) (242598319882697116098721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P07LogY ^ 2) = (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogY) := pow_two q11EdgeS003G035082P07LogY
  have hBridge8 : (q11EdgeS003G035082P07LogY ^ 2) = N3.frac (3273339406511840829601) (242598319882697116098721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P07LogH1 = N3.frac (4033377500100004551771664971437567098244887512538011744896126494579271854681322941989598305274723) (12002021330217638959952072915462790973543641660736745307312423039888844183371672193560491774278665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P07LogH2 = N3.frac (9990935646860262168302274566358421321177262422229220957178552380304022368) (49472813068206501213864871926945855315614196254965817474536359866725685865) := rfl
  have hInt19 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49472813068206501213864871926945855315614196254965817474536359866725685865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12002021330217638959952072915462790973543641660736745307312423039888844183371672193560491774278665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3273339406511840829601 : Int) * (9990935646860262168302274566358421321177262422229220957178552380304022368 : Int) * (12002021330217638959952072915462790973543641660736745307312423039888844183371672193560491774278665 : Int) = (32703723360791565120973999616636773730340292292429975791985481282990460224098877469434380515168 : Int) * 242598319882697116098721 * 49472813068206501213864871926945855315614196254965817474536359866725685865 := rfl
  have hBridge23 : ((q11EdgeS003G035082P07LogY ^ 2) * q11EdgeS003G035082P07LogH2) = N3.frac (32703723360791565120973999616636773730340292292429975791985481282990460224098877469434380515168) (12002021330217638959952072915462790973543641660736745307312423039888844183371672193560491774278665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12002021330217638959952072915462790973543641660736745307312423039888844183371672193560491774278665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12002021330217638959952072915462790973543641660736745307312423039888844183371672193560491774278665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12002021330217638959952072915462790973543641660736745307312423039888844183371672193560491774278665 + (32703723360791565120973999616636773730340292292429975791985481282990460224098877469434380515168 : Int) * 3) * (12002021330217638959952072915462790973543641660736745307312423039888844183371672193560491774278665 : Int) = (4033377500100004551771664971437567098244887512538011744896126494579271854681322941989598305274723 : Int) * 3 * 12002021330217638959952072915462790973543641660736745307312423039888844183371672193560491774278665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G035082P07LogY ^ 2) * q11EdgeS003G035082P07LogH2)) = N3.frac (4033377500100004551771664971437567098244887512538011744896126494579271854681322941989598305274723) (12002021330217638959952072915462790973543641660736745307312423039888844183371672193560491774278665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12002021330217638959952072915462790973543641660736745307312423039888844183371672193560491774278665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12002021330217638959952072915462790973543641660736745307312423039888844183371672193560491774278665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4033377500100004551771664971437567098244887512538011744896126494579271854681322941989598305274723 : Int) * 12002021330217638959952072915462790973543641660736745307312423039888844183371672193560491774278665 = (4033377500100004551771664971437567098244887512538011744896126494579271854681322941989598305274723 : Int) * 12002021330217638959952072915462790973543641660736745307312423039888844183371672193560491774278665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G035082P07LogY ^ 2) * q11EdgeS003G035082P07LogH2)) = q11EdgeS003G035082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P07LogY ^ 2) 1 4 q11EdgeS003G035082P07LogH2 q11EdgeS003G035082P07LogH1 q11EdgeS003G035082P07LogH2_exact hBridge32
theorem q11EdgeS003G035082P07LogH0_exact : hsum (q11EdgeS003G035082P07LogY ^ 2) 0 6 = q11EdgeS003G035082P07LogH0 := by
  have hBridge1 : q11EdgeS003G035082P07LogY = N3.frac (-57213105199) (492542708689) := rfl
  have hInt2 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57213105199 : Int) * (-57213105199 : Int) * (242598319882697116098721 : Int) = (3273339406511840829601 : Int) * 492542708689 * 492542708689 := rfl
  have hBridge6 : (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogY) = N3.frac (3273339406511840829601) (242598319882697116098721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P07LogY ^ 2) = (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogY) := pow_two q11EdgeS003G035082P07LogY
  have hBridge8 : (q11EdgeS003G035082P07LogY ^ 2) = N3.frac (3273339406511840829601) (242598319882697116098721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P07LogH0 = N3.frac (2924872823419508292497565071731531131700966628024280453267043295126726998419192833027019719658080996327839980153239562988) (2911670209907092731371726319876051993696206927978309694854109603674705307503920862533234717233206277882120884278704087465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P07LogH1 = N3.frac (4033377500100004551771664971437567098244887512538011744896126494579271854681322941989598305274723) (12002021330217638959952072915462790973543641660736745307312423039888844183371672193560491774278665) := rfl
  have hInt19 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12002021330217638959952072915462790973543641660736745307312423039888844183371672193560491774278665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2911670209907092731371726319876051993696206927978309694854109603674705307503920862533234717233206277882120884278704087465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3273339406511840829601 : Int) * (4033377500100004551771664971437567098244887512538011744896126494579271854681322941989598305274723 : Int) * (2911670209907092731371726319876051993696206927978309694854109603674705307503920862533234717233206277882120884278704087465 : Int) = (13202613512415561125838751855479138004759700045970758412933691452021690915271970493785002424874718445719095874535475523 : Int) * 242598319882697116098721 * 12002021330217638959952072915462790973543641660736745307312423039888844183371672193560491774278665 := rfl
  have hBridge23 : ((q11EdgeS003G035082P07LogY ^ 2) * q11EdgeS003G035082P07LogH1) = N3.frac (13202613512415561125838751855479138004759700045970758412933691452021690915271970493785002424874718445719095874535475523) (2911670209907092731371726319876051993696206927978309694854109603674705307503920862533234717233206277882120884278704087465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2911670209907092731371726319876051993696206927978309694854109603674705307503920862533234717233206277882120884278704087465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2911670209907092731371726319876051993696206927978309694854109603674705307503920862533234717233206277882120884278704087465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2911670209907092731371726319876051993696206927978309694854109603674705307503920862533234717233206277882120884278704087465 + (13202613512415561125838751855479138004759700045970758412933691452021690915271970493785002424874718445719095874535475523 : Int) * 1) * (2911670209907092731371726319876051993696206927978309694854109603674705307503920862533234717233206277882120884278704087465 : Int) = (2924872823419508292497565071731531131700966628024280453267043295126726998419192833027019719658080996327839980153239562988 : Int) * 1 * 2911670209907092731371726319876051993696206927978309694854109603674705307503920862533234717233206277882120884278704087465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G035082P07LogY ^ 2) * q11EdgeS003G035082P07LogH1)) = N3.frac (2924872823419508292497565071731531131700966628024280453267043295126726998419192833027019719658080996327839980153239562988) (2911670209907092731371726319876051993696206927978309694854109603674705307503920862533234717233206277882120884278704087465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2911670209907092731371726319876051993696206927978309694854109603674705307503920862533234717233206277882120884278704087465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2911670209907092731371726319876051993696206927978309694854109603674705307503920862533234717233206277882120884278704087465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2924872823419508292497565071731531131700966628024280453267043295126726998419192833027019719658080996327839980153239562988 : Int) * 2911670209907092731371726319876051993696206927978309694854109603674705307503920862533234717233206277882120884278704087465 = (2924872823419508292497565071731531131700966628024280453267043295126726998419192833027019719658080996327839980153239562988 : Int) * 2911670209907092731371726319876051993696206927978309694854109603674705307503920862533234717233206277882120884278704087465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G035082P07LogY ^ 2) * q11EdgeS003G035082P07LogH1)) = q11EdgeS003G035082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P07LogY ^ 2) 0 5 q11EdgeS003G035082P07LogH1 q11EdgeS003G035082P07LogH0 q11EdgeS003G035082P07LogH1_exact hBridge32
theorem q11EdgeS003G035082P07LogP0_exact : (q11EdgeS003G035082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G035082P07LogP0 := by
  have hBridge1 : q11EdgeS003G035082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G035082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G035082P07LogP1_exact : (q11EdgeS003G035082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G035082P07LogP1 := by
  have hBridge1 : q11EdgeS003G035082P07LogP1 = N3.frac (3273339406511840829601) (242598319882697116098721) := rfl
  have hBridge2 : q11EdgeS003G035082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G035082P07LogY = N3.frac (-57213105199) (492542708689) := rfl
  have hInt4 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57213105199 : Int) * (-57213105199 : Int) * (242598319882697116098721 : Int) = (3273339406511840829601 : Int) * 492542708689 * 492542708689 := rfl
  have hBridge8 : (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogY) = N3.frac (3273339406511840829601) (242598319882697116098721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P07LogY ^ 2) = (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogY) := pow_two q11EdgeS003G035082P07LogY
  have hBridge10 : (q11EdgeS003G035082P07LogY ^ 2) = N3.frac (3273339406511840829601) (242598319882697116098721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3273339406511840829601 : Int) * (242598319882697116098721 : Int) = (3273339406511840829601 : Int) * 1 * 242598319882697116098721 := rfl
  have hBridge15 : (q11EdgeS003G035082P07LogP0 * (q11EdgeS003G035082P07LogY ^ 2)) = N3.frac (3273339406511840829601) (242598319882697116098721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3273339406511840829601 : Int) * 242598319882697116098721 = (3273339406511840829601 : Int) * 242598319882697116098721 := rfl
  have hBridge19 : (q11EdgeS003G035082P07LogP0 * (q11EdgeS003G035082P07LogY ^ 2)) = q11EdgeS003G035082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P07LogY ^ 2) 0 q11EdgeS003G035082P07LogP0 q11EdgeS003G035082P07LogP1 q11EdgeS003G035082P07LogP0_exact hBridge19
theorem q11EdgeS003G035082P07LogP2_exact : (q11EdgeS003G035082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G035082P07LogP2 := by
  have hBridge1 : q11EdgeS003G035082P07LogP2 = N3.frac (10714750870223290350527350148858639917819201) (58853944809907434882549304068996939987017835841) := rfl
  have hBridge2 : q11EdgeS003G035082P07LogP1 = N3.frac (3273339406511840829601) (242598319882697116098721) := rfl
  have hBridge3 : q11EdgeS003G035082P07LogY = N3.frac (-57213105199) (492542708689) := rfl
  have hInt4 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57213105199 : Int) * (-57213105199 : Int) * (242598319882697116098721 : Int) = (3273339406511840829601 : Int) * 492542708689 * 492542708689 := rfl
  have hBridge8 : (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogY) = N3.frac (3273339406511840829601) (242598319882697116098721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P07LogY ^ 2) = (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogY) := pow_two q11EdgeS003G035082P07LogY
  have hBridge10 : (q11EdgeS003G035082P07LogY ^ 2) = N3.frac (3273339406511840829601) (242598319882697116098721) := hBridge9.trans hBridge8
  have hInt11 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58853944809907434882549304068996939987017835841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3273339406511840829601 : Int) * (3273339406511840829601 : Int) * (58853944809907434882549304068996939987017835841 : Int) = (10714750870223290350527350148858639917819201 : Int) * 242598319882697116098721 * 242598319882697116098721 := rfl
  have hBridge15 : (q11EdgeS003G035082P07LogP1 * (q11EdgeS003G035082P07LogY ^ 2)) = N3.frac (10714750870223290350527350148858639917819201) (58853944809907434882549304068996939987017835841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58853944809907434882549304068996939987017835841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58853944809907434882549304068996939987017835841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10714750870223290350527350148858639917819201 : Int) * 58853944809907434882549304068996939987017835841 = (10714750870223290350527350148858639917819201 : Int) * 58853944809907434882549304068996939987017835841 := rfl
  have hBridge19 : (q11EdgeS003G035082P07LogP1 * (q11EdgeS003G035082P07LogY ^ 2)) = q11EdgeS003G035082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P07LogY ^ 2) 1 q11EdgeS003G035082P07LogP1 q11EdgeS003G035082P07LogP2 q11EdgeS003G035082P07LogP1_exact hBridge19
theorem q11EdgeS003G035082P07LogP3_exact : (q11EdgeS003G035082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G035082P07LogP3 := by
  have hBridge1 : q11EdgeS003G035082P07LogP3 = N3.frac (35073016254458935297743853744144768954594209315547720302566968801) (14277868129352525602847004885121458965545222584405719328870522328059361) := rfl
  have hBridge2 : q11EdgeS003G035082P07LogP2 = N3.frac (10714750870223290350527350148858639917819201) (58853944809907434882549304068996939987017835841) := rfl
  have hBridge3 : q11EdgeS003G035082P07LogY = N3.frac (-57213105199) (492542708689) := rfl
  have hInt4 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57213105199 : Int) * (-57213105199 : Int) * (242598319882697116098721 : Int) = (3273339406511840829601 : Int) * 492542708689 * 492542708689 := rfl
  have hBridge8 : (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogY) = N3.frac (3273339406511840829601) (242598319882697116098721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P07LogY ^ 2) = (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogY) := pow_two q11EdgeS003G035082P07LogY
  have hBridge10 : (q11EdgeS003G035082P07LogY ^ 2) = N3.frac (3273339406511840829601) (242598319882697116098721) := hBridge9.trans hBridge8
  have hInt11 : (58853944809907434882549304068996939987017835841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14277868129352525602847004885121458965545222584405719328870522328059361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10714750870223290350527350148858639917819201 : Int) * (3273339406511840829601 : Int) * (14277868129352525602847004885121458965545222584405719328870522328059361 : Int) = (35073016254458935297743853744144768954594209315547720302566968801 : Int) * 58853944809907434882549304068996939987017835841 * 242598319882697116098721 := rfl
  have hBridge15 : (q11EdgeS003G035082P07LogP2 * (q11EdgeS003G035082P07LogY ^ 2)) = N3.frac (35073016254458935297743853744144768954594209315547720302566968801) (14277868129352525602847004885121458965545222584405719328870522328059361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14277868129352525602847004885121458965545222584405719328870522328059361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14277868129352525602847004885121458965545222584405719328870522328059361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35073016254458935297743853744144768954594209315547720302566968801 : Int) * 14277868129352525602847004885121458965545222584405719328870522328059361 = (35073016254458935297743853744144768954594209315547720302566968801 : Int) * 14277868129352525602847004885121458965545222584405719328870522328059361 := rfl
  have hBridge19 : (q11EdgeS003G035082P07LogP2 * (q11EdgeS003G035082P07LogY ^ 2)) = q11EdgeS003G035082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P07LogY ^ 2) 2 q11EdgeS003G035082P07LogP2 q11EdgeS003G035082P07LogP3 q11EdgeS003G035082P07LogP2_exact hBridge19
theorem q11EdgeS003G035082P07LogP4_exact : (q11EdgeS003G035082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G035082P07LogP4 := by
  have hBridge1 : q11EdgeS003G035082P07LogP4 = N3.frac (114805886210950757855200918513194110031840518629958610936239289477656060246963724278401) (3463786819687630291472459715862277337242032225320850016540381829693750125071189666251224177281) := rfl
  have hBridge2 : q11EdgeS003G035082P07LogP3 = N3.frac (35073016254458935297743853744144768954594209315547720302566968801) (14277868129352525602847004885121458965545222584405719328870522328059361) := rfl
  have hBridge3 : q11EdgeS003G035082P07LogY = N3.frac (-57213105199) (492542708689) := rfl
  have hInt4 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57213105199 : Int) * (-57213105199 : Int) * (242598319882697116098721 : Int) = (3273339406511840829601 : Int) * 492542708689 * 492542708689 := rfl
  have hBridge8 : (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogY) = N3.frac (3273339406511840829601) (242598319882697116098721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P07LogY ^ 2) = (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogY) := pow_two q11EdgeS003G035082P07LogY
  have hBridge10 : (q11EdgeS003G035082P07LogY ^ 2) = N3.frac (3273339406511840829601) (242598319882697116098721) := hBridge9.trans hBridge8
  have hInt11 : (14277868129352525602847004885121458965545222584405719328870522328059361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3463786819687630291472459715862277337242032225320850016540381829693750125071189666251224177281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35073016254458935297743853744144768954594209315547720302566968801 : Int) * (3273339406511840829601 : Int) * (3463786819687630291472459715862277337242032225320850016540381829693750125071189666251224177281 : Int) = (114805886210950757855200918513194110031840518629958610936239289477656060246963724278401 : Int) * 14277868129352525602847004885121458965545222584405719328870522328059361 * 242598319882697116098721 := rfl
  have hBridge15 : (q11EdgeS003G035082P07LogP3 * (q11EdgeS003G035082P07LogY ^ 2)) = N3.frac (114805886210950757855200918513194110031840518629958610936239289477656060246963724278401) (3463786819687630291472459715862277337242032225320850016540381829693750125071189666251224177281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3463786819687630291472459715862277337242032225320850016540381829693750125071189666251224177281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3463786819687630291472459715862277337242032225320850016540381829693750125071189666251224177281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (114805886210950757855200918513194110031840518629958610936239289477656060246963724278401 : Int) * 3463786819687630291472459715862277337242032225320850016540381829693750125071189666251224177281 = (114805886210950757855200918513194110031840518629958610936239289477656060246963724278401 : Int) * 3463786819687630291472459715862277337242032225320850016540381829693750125071189666251224177281 := rfl
  have hBridge19 : (q11EdgeS003G035082P07LogP3 * (q11EdgeS003G035082P07LogY ^ 2)) = q11EdgeS003G035082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P07LogY ^ 2) 3 q11EdgeS003G035082P07LogP3 q11EdgeS003G035082P07LogP4 q11EdgeS003G035082P07LogP3_exact hBridge19
theorem q11EdgeS003G035082P07LogP5_exact : (q11EdgeS003G035082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G035082P07LogP5 := by
  have hBridge1 : q11EdgeS003G035082P07LogP5 = N3.frac (375798631433819484454284251008198916858653957081964780907098731046551047762390718362760057545815392925748001) (840308862888049850323730539646768252148977468392008569943465975086495038240669801596893136286639618436398523601357601) := rfl
  have hBridge2 : q11EdgeS003G035082P07LogP4 = N3.frac (114805886210950757855200918513194110031840518629958610936239289477656060246963724278401) (3463786819687630291472459715862277337242032225320850016540381829693750125071189666251224177281) := rfl
  have hBridge3 : q11EdgeS003G035082P07LogY = N3.frac (-57213105199) (492542708689) := rfl
  have hInt4 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57213105199 : Int) * (-57213105199 : Int) * (242598319882697116098721 : Int) = (3273339406511840829601 : Int) * 492542708689 * 492542708689 := rfl
  have hBridge8 : (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogY) = N3.frac (3273339406511840829601) (242598319882697116098721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P07LogY ^ 2) = (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogY) := pow_two q11EdgeS003G035082P07LogY
  have hBridge10 : (q11EdgeS003G035082P07LogY ^ 2) = N3.frac (3273339406511840829601) (242598319882697116098721) := hBridge9.trans hBridge8
  have hInt11 : (3463786819687630291472459715862277337242032225320850016540381829693750125071189666251224177281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (840308862888049850323730539646768252148977468392008569943465975086495038240669801596893136286639618436398523601357601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (114805886210950757855200918513194110031840518629958610936239289477656060246963724278401 : Int) * (3273339406511840829601 : Int) * (840308862888049850323730539646768252148977468392008569943465975086495038240669801596893136286639618436398523601357601 : Int) = (375798631433819484454284251008198916858653957081964780907098731046551047762390718362760057545815392925748001 : Int) * 3463786819687630291472459715862277337242032225320850016540381829693750125071189666251224177281 * 242598319882697116098721 := rfl
  have hBridge15 : (q11EdgeS003G035082P07LogP4 * (q11EdgeS003G035082P07LogY ^ 2)) = N3.frac (375798631433819484454284251008198916858653957081964780907098731046551047762390718362760057545815392925748001) (840308862888049850323730539646768252148977468392008569943465975086495038240669801596893136286639618436398523601357601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (840308862888049850323730539646768252148977468392008569943465975086495038240669801596893136286639618436398523601357601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (840308862888049850323730539646768252148977468392008569943465975086495038240669801596893136286639618436398523601357601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (375798631433819484454284251008198916858653957081964780907098731046551047762390718362760057545815392925748001 : Int) * 840308862888049850323730539646768252148977468392008569943465975086495038240669801596893136286639618436398523601357601 = (375798631433819484454284251008198916858653957081964780907098731046551047762390718362760057545815392925748001 : Int) * 840308862888049850323730539646768252148977468392008569943465975086495038240669801596893136286639618436398523601357601 := rfl
  have hBridge19 : (q11EdgeS003G035082P07LogP4 * (q11EdgeS003G035082P07LogY ^ 2)) = q11EdgeS003G035082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P07LogY ^ 2) 4 q11EdgeS003G035082P07LogP4 q11EdgeS003G035082P07LogP5 q11EdgeS003G035082P07LogP4_exact hBridge19
theorem q11EdgeS003G035082P07LogP6_exact : (q11EdgeS003G035082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G035082P07LogP6 := by
  have hBridge1 : q11EdgeS003G035082P07LogP6 = N3.frac (1230116469185540682830819645401491717434655184091991155496377004081824784840102726421968139301442628383581214480138049425307377601) (203857518319180588780215799725428614735045068897508734420885097383188753165393136631332614933803603035330318072273936101708705735828339728321) := rfl
  have hBridge2 : q11EdgeS003G035082P07LogP5 = N3.frac (375798631433819484454284251008198916858653957081964780907098731046551047762390718362760057545815392925748001) (840308862888049850323730539646768252148977468392008569943465975086495038240669801596893136286639618436398523601357601) := rfl
  have hBridge3 : q11EdgeS003G035082P07LogY = N3.frac (-57213105199) (492542708689) := rfl
  have hInt4 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57213105199 : Int) * (-57213105199 : Int) * (242598319882697116098721 : Int) = (3273339406511840829601 : Int) * 492542708689 * 492542708689 := rfl
  have hBridge8 : (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogY) = N3.frac (3273339406511840829601) (242598319882697116098721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P07LogY ^ 2) = (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogY) := pow_two q11EdgeS003G035082P07LogY
  have hBridge10 : (q11EdgeS003G035082P07LogY ^ 2) = N3.frac (3273339406511840829601) (242598319882697116098721) := hBridge9.trans hBridge8
  have hInt11 : (840308862888049850323730539646768252148977468392008569943465975086495038240669801596893136286639618436398523601357601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (203857518319180588780215799725428614735045068897508734420885097383188753165393136631332614933803603035330318072273936101708705735828339728321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (375798631433819484454284251008198916858653957081964780907098731046551047762390718362760057545815392925748001 : Int) * (3273339406511840829601 : Int) * (203857518319180588780215799725428614735045068897508734420885097383188753165393136631332614933803603035330318072273936101708705735828339728321 : Int) = (1230116469185540682830819645401491717434655184091991155496377004081824784840102726421968139301442628383581214480138049425307377601 : Int) * 840308862888049850323730539646768252148977468392008569943465975086495038240669801596893136286639618436398523601357601 * 242598319882697116098721 := rfl
  have hBridge15 : (q11EdgeS003G035082P07LogP5 * (q11EdgeS003G035082P07LogY ^ 2)) = N3.frac (1230116469185540682830819645401491717434655184091991155496377004081824784840102726421968139301442628383581214480138049425307377601) (203857518319180588780215799725428614735045068897508734420885097383188753165393136631332614933803603035330318072273936101708705735828339728321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (203857518319180588780215799725428614735045068897508734420885097383188753165393136631332614933803603035330318072273936101708705735828339728321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (203857518319180588780215799725428614735045068897508734420885097383188753165393136631332614933803603035330318072273936101708705735828339728321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1230116469185540682830819645401491717434655184091991155496377004081824784840102726421968139301442628383581214480138049425307377601 : Int) * 203857518319180588780215799725428614735045068897508734420885097383188753165393136631332614933803603035330318072273936101708705735828339728321 = (1230116469185540682830819645401491717434655184091991155496377004081824784840102726421968139301442628383581214480138049425307377601 : Int) * 203857518319180588780215799725428614735045068897508734420885097383188753165393136631332614933803603035330318072273936101708705735828339728321 := rfl
  have hBridge19 : (q11EdgeS003G035082P07LogP5 * (q11EdgeS003G035082P07LogY ^ 2)) = q11EdgeS003G035082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P07LogY ^ 2) 5 q11EdgeS003G035082P07LogP5 q11EdgeS003G035082P07LogP6 q11EdgeS003G035082P07LogP5_exact hBridge19
def q11EdgeS003G035082P07LogPositive : QI := ⟨((505529529875 : Rat) / 1099511627776), ((63191191235 : Rat) / 137438953472)⟩
theorem q11EdgeS003G035082P07LogPositive_exact : logPos q11EdgeS003G035082P07LogArgument q11EdgeS003G035082P07LogK = q11EdgeS003G035082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G035082P07LogArgument q11EdgeS003G035082P07LogK q11EdgeS003G035082P07LogDown q11EdgeS003G035082P07LogUp q11EdgeS003G035082P07LogY q11EdgeS003G035082P07LogH0 q11EdgeS003G035082P07LogP6 q11EdgeS003G035082P07LogPositive
    q11EdgeS003G035082P07LogDown_exact q11EdgeS003G035082P07LogUp_exact q11EdgeS003G035082P07LogY_exact q11EdgeS003G035082P07LogH0_exact q11EdgeS003G035082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P07LogDown = N3.frac (217664801745) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G035082P07LogUp = N3.frac (870659206981) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G035082P07LogY = N3.frac (-57213105199) (492542708689) := rfl
  have hBridge7 : q11EdgeS003G035082P07LogH0 = N3.frac (2924872823419508292497565071731531131700966628024280453267043295126726998419192833027019719658080996327839980153239562988) (2911670209907092731371726319876051993696206927978309694854109603674705307503920862533234717233206277882120884278704087465) := rfl
  have hBridge8 : q11EdgeS003G035082P07LogP6 = N3.frac (1230116469185540682830819645401491717434655184091991155496377004081824784840102726421968139301442628383581214480138049425307377601) (203857518319180588780215799725428614735045068897508734420885097383188753165393136631332614933803603035330318072273936101708705735828339728321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (217664801745 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217664801744 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G035082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (492542708689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 492542708688 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-57213105199 : Int) * 1 < (0 : Int) * 492542708689 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57213105198 rfl
  have hBridge16 : q11EdgeS003G035082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G035082P07LogY) = N3.frac (57213105199) (492542708689) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-57213105199) (492542708689))
  have hInt18 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2911670209907092731371726319876051993696206927978309694854109603674705307503920862533234717233206277882120884278704087465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1434121931996708656942933528141744307718528513291484195743152188877227620191825859120016641911056407804339450586768827238707071483385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-57213105199 : Int) * (2924872823419508292497565071731531131700966628024280453267043295126726998419192833027019719658080996327839980153239562988 : Int) * (1434121931996708656942933528141744307718528513291484195743152188877227620191825859120016641911056407804339450586768827238707071483385 : Int) = (-167341056539996478847516052900324071723350927499141459099046751283773035797110786256641720830245276353367441476945367257881230774612 : Int) * 492542708689 * 2911670209907092731371726319876051993696206927978309694854109603674705307503920862533234717233206277882120884278704087465 := rfl
  have hBridge22 : (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogH0) = N3.frac (-167341056539996478847516052900324071723350927499141459099046751283773035797110786256641720830245276353367441476945367257881230774612) (1434121931996708656942933528141744307718528513291484195743152188877227620191825859120016641911056407804339450586768827238707071483385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1434121931996708656942933528141744307718528513291484195743152188877227620191825859120016641911056407804339450586768827238707071483385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1434121931996708656942933528141744307718528513291484195743152188877227620191825859120016641911056407804339450586768827238707071483385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-167341056539996478847516052900324071723350927499141459099046751283773035797110786256641720830245276353367441476945367257881230774612 : Int) * (1434121931996708656942933528141744307718528513291484195743152188877227620191825859120016641911056407804339450586768827238707071483385 : Int) = (-334682113079992957695032105800648143446701854998282918198093502567546071594221572513283441660490552706734882953890734515762461549224 : Int) * 1 * 1434121931996708656942933528141744307718528513291484195743152188877227620191825859120016641911056407804339450586768827238707071483385 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogH0)) = N3.frac (-334682113079992957695032105800648143446701854998282918198093502567546071594221572513283441660490552706734882953890734515762461549224) (1434121931996708656942933528141744307718528513291484195743152188877227620191825859120016641911056407804339450586768827238707071483385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (203857518319180588780215799725428614735045068897508734420885097383188753165393136631332614933803603035330318072273936101708705735828339728321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (100408534259546645660757332490716952373108116289271578975699075637949334256243358331966434947205039068569297029161733357151311324377321324916935706081169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57213105199 : Int) * (1230116469185540682830819645401491717434655184091991155496377004081824784840102726421968139301442628383581214480138049425307377601 : Int) * (100408534259546645660757332490716952373108116289271578975699075637949334256243358331966434947205039068569297029161733357151311324377321324916935706081169 : Int) = (70378782958534780936493977491751422221116109455745801272791784597897893818942337680746780018479723470172895348412320317812772487596829247599 : Int) * 492542708689 * 203857518319180588780215799725428614735045068897508734420885097383188753165393136631332614933803603035330318072273936101708705735828339728321 := rfl
  have hBridge32 : ((-q11EdgeS003G035082P07LogY) * q11EdgeS003G035082P07LogP6) = N3.frac (70378782958534780936493977491751422221116109455745801272791784597897893818942337680746780018479723470172895348412320317812772487596829247599) (100408534259546645660757332490716952373108116289271578975699075637949334256243358331966434947205039068569297029161733357151311324377321324916935706081169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (492542708689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-57213105199 : Int) * (-57213105199 : Int) * (242598319882697116098721 : Int) = (3273339406511840829601 : Int) * 492542708689 * 492542708689 := rfl
  have hBridge37 : (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogY) = N3.frac (3273339406511840829601) (242598319882697116098721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G035082P07LogY ^ 2) = (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogY) := pow_two q11EdgeS003G035082P07LogY
  have hBridge39 : (q11EdgeS003G035082P07LogY ^ 2) = N3.frac (3273339406511840829601) (242598319882697116098721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 242598319882697116098721 - (3273339406511840829601 : Int) * 1) * (242598319882697116098721 : Int) = (239324980476185275269120 : Int) * 1 * 242598319882697116098721 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G035082P07LogY ^ 2)) = N3.frac (239324980476185275269120) (242598319882697116098721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (100408534259546645660757332490716952373108116289271578975699075637949334256243358331966434947205039068569297029161733357151311324377321324916935706081169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (242598319882697116098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (99053738347931141802605868110839275258652151606652969727793054298732959262224534639728844746964298532761091684506339331267037059342605980531368321351680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (239324980476185275269120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (70378782958534780936493977491751422221116109455745801272791784597897893818942337680746780018479723470172895348412320317812772487596829247599 : Int) * 242598319882697116098721 * (99053738347931141802605868110839275258652151606652969727793054298732959262224534639728844746964298532761091684506339331267037059342605980531368321351680 : Int) = (70378782958534780936493977491751422221116109455745801272791784597897893818942337680746780018479723470172895348412320317812772487596829247599 : Int) * 100408534259546645660757332490716952373108116289271578975699075637949334256243358331966434947205039068569297029161733357151311324377321324916935706081169 * (239324980476185275269120 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G035082P07LogY) * q11EdgeS003G035082P07LogP6) / ((1 : Rat) - (q11EdgeS003G035082P07LogY ^ 2))) = N3.frac (70378782958534780936493977491751422221116109455745801272791784597897893818942337680746780018479723470172895348412320317812772487596829247599) (99053738347931141802605868110839275258652151606652969727793054298732959262224534639728844746964298532761091684506339331267037059342605980531368321351680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (99053738347931141802605868110839275258652151606652969727793054298732959262224534639728844746964298532761091684506339331267037059342605980531368321351680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (49526869173965570901302934055419637629326075803326484863896527149366479631112267319864422373482149266380545842253169665633518529671302990265684160675840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (70378782958534780936493977491751422221116109455745801272791784597897893818942337680746780018479723470172895348412320317812772487596829247599 : Int) * (49526869173965570901302934055419637629326075803326484863896527149366479631112267319864422373482149266380545842253169665633518529671302990265684160675840 : Int) = (70378782958534780936493977491751422221116109455745801272791784597897893818942337680746780018479723470172895348412320317812772487596829247599 : Int) * 1 * 99053738347931141802605868110839275258652151606652969727793054298732959262224534639728844746964298532761091684506339331267037059342605980531368321351680 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G035082P07LogY) * q11EdgeS003G035082P07LogP6) / ((1 : Rat) - (q11EdgeS003G035082P07LogY ^ 2)))) = N3.frac (70378782958534780936493977491751422221116109455745801272791784597897893818942337680746780018479723470172895348412320317812772487596829247599) (49526869173965570901302934055419637629326075803326484863896527149366479631112267319864422373482149266380545842253169665633518529671302990265684160675840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G035082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G035082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G035082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G035082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((870659206981 : Int) * 274877906944 - (217664801745 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G035082P07LogUp - q11EdgeS003G035082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (870659206980 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (217664801745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (870659206980 : Int) = (1 : Int) * 1099511627776 * (217664801745 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G035082P07LogUp - q11EdgeS003G035082P07LogDown) / q11EdgeS003G035082P07LogDown) = N3.frac (1) (870659206980) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1434121931996708656942933528141744307718528513291484195743152188877227620191825859120016641911056407804339450586768827238707071483385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (49526869173965570901302934055419637629326075803326484863896527149366479631112267319864422373482149266380545842253169665633518529671302990265684160675840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2288141355837209375640195553360387258474864702113683600712019554300731358957386750177736313654875296106781217912096438552268556070814198150274608223223808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-334682113079992957695032105800648143446701854998282918198093502567546071594221572513283441660490552706734882953890734515762461549224 : Int) * 49526869173965570901302934055419637629326075803326484863896527149366479631112267319864422373482149266380545842253169665633518529671302990265684160675840 - (70378782958534780936493977491751422221116109455745801272791784597897893818942337680746780018479723470172895348412320317812772487596829247599 : Int) * 1434121931996708656942933528141744307718528513291484195743152188877227620191825859120016641911056407804339450586768827238707071483385) * (2288141355837209375640195553360387258474864702113683600712019554300731358957386750177736313654875296106781217912096438552268556070814198150274608223223808 : Int) = (-533985267860569814073694964547652255938897743652645954002483740600186114946267559664783110103085799447188843380802008405749477404751062594901307702753493 : Int) * 1434121931996708656942933528141744307718528513291484195743152188877227620191825859120016641911056407804339450586768827238707071483385 * 49526869173965570901302934055419637629326075803326484863896527149366479631112267319864422373482149266380545842253169665633518529671302990265684160675840 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082P07LogY) * q11EdgeS003G035082P07LogP6) / ((1 : Rat) - (q11EdgeS003G035082P07LogY ^ 2))))) = N3.frac (-533985267860569814073694964547652255938897743652645954002483740600186114946267559664783110103085799447188843380802008405749477404751062594901307702753493) (2288141355837209375640195553360387258474864702113683600712019554300731358957386750177736313654875296106781217912096438552268556070814198150274608223223808) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G035082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2288141355837209375640195553360387258474864702113683600712019554300731358957386750177736313654875296106781217912096438552268556070814198150274608223223808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1091070821684460342235658432655519131886894560868112373691568162107816390494054198349826962306440017751112564998672694469579961810500239443909935104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-533985267860569814073694964547652255938897743652645954002483740600186114946267559664783110103085799447188843380802008405749477404751062594901307702753493 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2288141355837209375640195553360387258474864702113683600712019554300731358957386750177736313654875296106781217912096438552268556070814198150274608223223808) * (1091070821684460342235658432655519131886894560868112373691568162107816390494054198349826962306440017751112564998672694469579961810500239443909935104000000000000000000000 : Int) = (501648646192837916948779764574671925339534474876712009613779403342510780952687387586149279039571354482177565823075404358154152789449416786801635341239530844274972808743 : Int) * 2288141355837209375640195553360387258474864702113683600712019554300731358957386750177736313654875296106781217912096438552268556070814198150274608223223808 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082P07LogY) * q11EdgeS003G035082P07LogP6) / ((1 : Rat) - (q11EdgeS003G035082P07LogY ^ 2))))) + ((q11EdgeS003G035082P07LogK : Rat) * L2.lo)) = N3.frac (501648646192837916948779764574671925339534474876712009613779403342510780952687387586149279039571354482177565823075404358154152789449416786801635341239530844274972808743) (1091070821684460342235658432655519131886894560868112373691568162107816390494054198349826962306440017751112564998672694469579961810500239443909935104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1434121931996708656942933528141744307718528513291484195743152188877227620191825859120016641911056407804339450586768827238707071483385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (49526869173965570901302934055419637629326075803326484863896527149366479631112267319864422373482149266380545842253169665633518529671302990265684160675840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (11440706779186046878200977766801936292374323510568418003560097771503656794786933750888681568274376480533906089560482192761342780354070990751373041116119040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-334682113079992957695032105800648143446701854998282918198093502567546071594221572513283441660490552706734882953890734515762461549224 : Int) * 49526869173965570901302934055419637629326075803326484863896527149366479631112267319864422373482149266380545842253169665633518529671302990265684160675840 + (70378782958534780936493977491751422221116109455745801272791784597897893818942337680746780018479723470172895348412320317812772487596829247599 : Int) * 1434121931996708656942933528141744307718528513291484195743152188877227620191825859120016641911056407804339450586768827238707071483385) * (11440706779186046878200977766801936292374323510568418003560097771503656794786933750888681568274376480533906089560482192761342780354070990751373041116119040 : Int) = (-2669926339270334072641631753945601062093299561197074127443864142812900770247108971379564190506923984867406584660790164377780895036925812085236803401376727 : Int) * 1434121931996708656942933528141744307718528513291484195743152188877227620191825859120016641911056407804339450586768827238707071483385 * 49526869173965570901302934055419637629326075803326484863896527149366479631112267319864422373482149266380545842253169665633518529671302990265684160675840 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082P07LogY) * q11EdgeS003G035082P07LogP6) / ((1 : Rat) - (q11EdgeS003G035082P07LogY ^ 2))))) = N3.frac (-2669926339270334072641631753945601062093299561197074127443864142812900770247108971379564190506923984867406584660790164377780895036925812085236803401376727) (11440706779186046878200977766801936292374323510568418003560097771503656794786933750888681568274376480533906089560482192761342780354070990751373041116119040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (11440706779186046878200977766801936292374323510568418003560097771503656794786933750888681568274376480533906089560482192761342780354070990751373041116119040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (870659206980 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (11440706779186046878200977766801936292374323510568418003560097771503656794786933750888681568274376480533906089560482192761342780354070990751373041116119040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2669926339270334072641631753945601062093299561197074127443864142812900770247108971379564190506923984867406584660790164377780895036925812085236803401376727 : Int) * 870659206980 + (1 : Int) * 11440706779186046878200977766801936292374323510568418003560097771503656794786933750888681568274376480533906089560482192761342780354070990751373041116119040) * (11440706779186046878200977766801936292374323510568418003560097771503656794786933750888681568274376480533906089560482192761342780354070990751373041116119040 : Int) = (-2669926339257193791475973728001686432031068761295110948056492567482729674637128155192104347709169158593307960207817626549188297440547100922900648132305879 : Int) * 11440706779186046878200977766801936292374323510568418003560097771503656794786933750888681568274376480533906089560482192761342780354070990751373041116119040 * 870659206980 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082P07LogY) * q11EdgeS003G035082P07LogP6) / ((1 : Rat) - (q11EdgeS003G035082P07LogY ^ 2))))) + ((q11EdgeS003G035082P07LogUp - q11EdgeS003G035082P07LogDown) / q11EdgeS003G035082P07LogDown)) = N3.frac (-2669926339257193791475973728001686432031068761295110948056492567482729674637128155192104347709169158593307960207817626549188297440547100922900648132305879) (11440706779186046878200977766801936292374323510568418003560097771503656794786933750888681568274376480533906089560482192761342780354070990751373041116119040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G035082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (11440706779186046878200977766801936292374323510568418003560097771503656794786933750888681568274376480533906089560482192761342780354070990751373041116119040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1091070821684460342235658432655519131886894560868112373691568162107816390494054198349826962306440017751112564998672694469579961810500239443909935104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2669926339257193791475973728001686432031068761295110948056492567482729674637128155192104347709169158593307960207817626549188297440547100922900648132305879 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 11440706779186046878200977766801936292374323510568418003560097771503656794786933750888681568274376480533906089560482192761342780354070990751373041116119040) * (1091070821684460342235658432655519131886894560868112373691568162107816390494054198349826962306440017751112564998672694469579961810500239443909935104000000000000000000000 : Int) = (501648646197191943638685103006579664458265109063925979631050488989022747476598839012017776850034952008110348784393114467873714907290059166978869338757656091348277275097 : Int) * 11440706779186046878200977766801936292374323510568418003560097771503656794786933750888681568274376480533906089560482192761342780354070990751373041116119040 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082P07LogY) * q11EdgeS003G035082P07LogP6) / ((1 : Rat) - (q11EdgeS003G035082P07LogY ^ 2))))) + ((q11EdgeS003G035082P07LogUp - q11EdgeS003G035082P07LogDown) / q11EdgeS003G035082P07LogDown)) + ((q11EdgeS003G035082P07LogK : Rat) * L2.hi)) = N3.frac (501648646197191943638685103006579664458265109063925979631050488989022747476598839012017776850034952008110348784393114467873714907290059166978869338757656091348277275097) (1091070821684460342235658432655519131886894560868112373691568162107816390494054198349826962306440017751112564998672694469579961810500239443909935104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1091070821684460342235658432655519131886894560868112373691568162107816390494054198349826962306440017751112564998672694469579961810500239443909935104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (505529529875 : Int) * 1091070821684460342235658432655519131886894560868112373691568162107816390494054198349826962306440017751112564998672694469579961810500239443909935104000000000000000000000 ≤ (501648646192837916948779764574671925339534474876712009613779403342510780952687387586149279039571354482177565823075404358154152789449416786801635341239530844274972808743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 638730853811924243003654364389562928411578454245981606623875074839647691953984186153970025393579237214635834017206449479099365415404701898166548107334923479154654445568 rfl
  have hInt115 : (501648646192837916948779764574671925339534474876712009613779403342510780952687387586149279039571354482177565823075404358154152789449416786801635341239530844274972808743 : Int) * 1099511627776 < ((505529529875 : Int)+1) * 1091070821684460342235658432655519131886894560868112373691568162107816390494054198349826962306440017751112564998672694469579961810500239443909935104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452339967872536099232004068265956203475316106622130767067693087268168698540070012195856936912860780536476730981466244990480596395095537545743386996665076520845345554431 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082P07LogY) * q11EdgeS003G035082P07LogP6) / ((1 : Rat) - (q11EdgeS003G035082P07LogY ^ 2))))) + ((q11EdgeS003G035082P07LogK : Rat) * L2.lo))) = N3.frac (505529529875) 1099511627776 := root129_rdn_cert (505529529875 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1091070821684460342235658432655519131886894560868112373691568162107816390494054198349826962306440017751112564998672694469579961810500239443909935104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((505529529880 : Int)-1) * 1091070821684460342235658432655519131886894560868112373691568162107816390494054198349826962306440017751112564998672694469579961810500239443909935104000000000000000000000 < (501648646197191943638685103006579664458265109063925979631050488989022747476598839012017776850034952008110348784393114467873714907290059166978869338757656091348277275097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061750540272050720680070209254957726924427110870522324512684075777082513721195614857384217099099732770338658657162974657690151771565332110928242164746097275292218294271 rfl
  have hInt119 : (501648646197191943638685103006579664458265109063925979631050488989022747476598839012017776850034952008110348784393114467873714907290059166978869338757656091348277275097 : Int) * 1099511627776 ≤ (505529529880 : Int) * 1091070821684460342235658432655519131886894560868112373691568162107816390494054198349826962306440017751112564998672694469579961810500239443909935104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29320281412409621555588223400561404962467449997590049178884086330733876772858583492442745207340284980773906341509719811889810038934907332981692939253902724707781705728 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082P07LogY) * q11EdgeS003G035082P07LogP6) / ((1 : Rat) - (q11EdgeS003G035082P07LogY ^ 2))))) + ((q11EdgeS003G035082P07LogUp - q11EdgeS003G035082P07LogDown) / q11EdgeS003G035082P07LogDown)) + ((q11EdgeS003G035082P07LogK : Rat) * L2.hi))) = N3.frac (505529529880) 1099511627776 := root129_rup_cert (505529529880 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G035082P07LogPositive.lo = N3.frac (505529529875) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G035082P07LogPositive.hi = N3.frac (63191191235) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (505529529875 : Int) * 1099511627776 = (505529529875 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082P07LogY) * q11EdgeS003G035082P07LogP6) / ((1 : Rat) - (q11EdgeS003G035082P07LogY ^ 2))))) + ((q11EdgeS003G035082P07LogK : Rat) * L2.lo))) = q11EdgeS003G035082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (505529529880 : Int) * 137438953472 = (63191191235 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G035082P07LogY * q11EdgeS003G035082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082P07LogY) * q11EdgeS003G035082P07LogP6) / ((1 : Rat) - (q11EdgeS003G035082P07LogY ^ 2))))) + ((q11EdgeS003G035082P07LogUp - q11EdgeS003G035082P07LogDown) / q11EdgeS003G035082P07LogDown)) + ((q11EdgeS003G035082P07LogK : Rat) * L2.hi))) = q11EdgeS003G035082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G035082P07LogValue : QI := ⟨((505529529875 : Rat) / 1099511627776), ((63191191235 : Rat) / 137438953472)⟩
theorem q11EdgeS003G035082P07LogValue_exact : logI q11EdgeS003G035082P07LogArgument = q11EdgeS003G035082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G035082P07LogArgument q11EdgeS003G035082P07LogK q11EdgeS003G035082P07LogPositive q11EdgeS003G035082P07LogValue q11EdgeS003G035082P07LogK_exact q11EdgeS003G035082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P07LogArgument = N3.frac (680739845179105661496573397565177610094009) (429836019227814581076133803171216094140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (429836019227814581076133803171216094140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 429836019227814581076133803171216094140624 rfl
  have hInt7 : (0 : Int) * 429836019227814581076133803171216094140625 < (680739845179105661496573397565177610094009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 680739845179105661496573397565177610094008 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G035082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082P07LogPositive.lo = N3.frac (505529529875) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G035082P07LogPositive.hi = N3.frac (63191191235) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G035082P07LogValue.lo = N3.frac (505529529875) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G035082P07LogValue.hi = N3.frac (63191191235) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (505529529875 : Int) * 1099511627776 = (505529529875 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G035082P07LogPositive.lo = q11EdgeS003G035082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (63191191235 : Int) * 137438953472 = (63191191235 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G035082P07LogPositive.hi = q11EdgeS003G035082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G035082P07AtanMagnitude : Rat := ((761829898154134849003 : Rat) / 316788654243750000000)
def q11EdgeS003G035082P07AtanReduced : Rat := ((316788654243750000000 : Rat) / 761829898154134849003)
def q11EdgeS003G035082P07AtanRatio : Rat := ((-128252589666634849003 : Rat) / 1840448450552019698006)
def q11EdgeS003G035082P07AtanDown : Rat := ((-19155007247 : Rat) / 274877906944)
def q11EdgeS003G035082P07AtanUp : Rat := ((-76620028987 : Rat) / 1099511627776)
def q11EdgeS003G035082P07AtanIndex : Nat := 2
theorem q11EdgeS003G035082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G035082P07AtanArgument = q11EdgeS003G035082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G035082P07AtanArgument = N3.frac (761829898154134849003) (316788654243750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (316788654243750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316788654243749999999 rfl
  have hInt5 : (0 : Int) * 316788654243750000000 ≤ (761829898154134849003 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 761829898154134849003 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G035082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G035082P07AtanMagnitude = N3.frac (761829898154134849003) (316788654243750000000) := rfl
  have hInt8 : (316788654243750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (316788654243750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (761829898154134849003 : Int) * 316788654243750000000 = (761829898154134849003 : Int) * 316788654243750000000 := rfl
  have hBridge11 : q11EdgeS003G035082P07AtanArgument = q11EdgeS003G035082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G035082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G035082P07AtanMagnitude = q11EdgeS003G035082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G035082P07AtanMagnitude = N3.frac (761829898154134849003) (316788654243750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (316788654243750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316788654243749999999 rfl
  have hInt5 : (1 : Int) * 316788654243750000000 < (761829898154134849003 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 445041243910384849002 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G035082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (316788654243750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (761829898154134849003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (761829898154134849003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 316788654243750000000 * (761829898154134849003 : Int) = (316788654243750000000 : Int) * 1 * (761829898154134849003 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G035082P07AtanMagnitude) = N3.frac (316788654243750000000) (761829898154134849003) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G035082P07AtanReduced = N3.frac (316788654243750000000) (761829898154134849003) := rfl
  have hInt14 : (761829898154134849003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (761829898154134849003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (316788654243750000000 : Int) * 761829898154134849003 = (316788654243750000000 : Int) * 761829898154134849003 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G035082P07AtanMagnitude) = q11EdgeS003G035082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G035082P07AtanIndex_exact : atIdx q11EdgeS003G035082P07AtanReduced = q11EdgeS003G035082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G035082P07AtanReduced = N3.frac (316788654243750000000) (761829898154134849003) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (761829898154134849003 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 761829898154134849002 rfl
  have hInt12 : (1 : Int) * 761829898154134849003 ≤ (316788654243750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1772479335795865150997 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G035082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (761829898154134849003 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 761829898154134849002 rfl
  have hInt24 : (3 : Int) * 761829898154134849003 ≤ (316788654243750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 248819539487595452991 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G035082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (761829898154134849003 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 761829898154134849002 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (316788654243750000000 : Int) * 8 < (5 : Int) * 761829898154134849003 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1274840256820674245014 rfl
  have hBridge37 : q11EdgeS003G035082P07AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G035082P07AtanIndex]
theorem q11EdgeS003G035082P07AtanRatio_exact : (q11EdgeS003G035082P07AtanReduced - (q11EdgeS003G035082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G035082P07AtanReduced * ((q11EdgeS003G035082P07AtanIndex : Rat) / 4)) = q11EdgeS003G035082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G035082P07AtanReduced = N3.frac (316788654243750000000) (761829898154134849003) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G035082P07AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G035082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G035082P07AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G035082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (761829898154134849003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1523659796308269698006 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((316788654243750000000 : Int) * 2 - (1 : Int) * 761829898154134849003) * (1523659796308269698006 : Int) = (-128252589666634849003 : Int) * 761829898154134849003 * 2 := rfl
  have hBridge16 : (q11EdgeS003G035082P07AtanReduced - ((q11EdgeS003G035082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-128252589666634849003) (1523659796308269698006) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (761829898154134849003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (761829898154134849003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (316788654243750000000 : Int) * (1 : Int) * (761829898154134849003 : Int) = (158394327121875000000 : Int) * 761829898154134849003 * 2 := rfl
  have hBridge22 : (q11EdgeS003G035082P07AtanReduced * ((q11EdgeS003G035082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (158394327121875000000) (761829898154134849003) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (761829898154134849003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (761829898154134849003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 761829898154134849003 + (158394327121875000000 : Int) * 1) * (761829898154134849003 : Int) = (920224225276009849003 : Int) * 1 * 761829898154134849003 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G035082P07AtanReduced * ((q11EdgeS003G035082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (920224225276009849003) (761829898154134849003) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1523659796308269698006 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (761829898154134849003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1840448450552019698006 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (920224225276009849003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-128252589666634849003 : Int) * 761829898154134849003 * (1840448450552019698006 : Int) = (-128252589666634849003 : Int) * 1523659796308269698006 * (920224225276009849003 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G035082P07AtanReduced - ((q11EdgeS003G035082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G035082P07AtanReduced * ((q11EdgeS003G035082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-128252589666634849003) (1840448450552019698006) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G035082P07AtanRatio = N3.frac (-128252589666634849003) (1840448450552019698006) := rfl
  have hInt35 : (1840448450552019698006 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1840448450552019698006 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-128252589666634849003 : Int) * 1840448450552019698006 = (-128252589666634849003 : Int) * 1840448450552019698006 := rfl
  have hBridge38 : ((q11EdgeS003G035082P07AtanReduced - ((q11EdgeS003G035082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G035082P07AtanReduced * ((q11EdgeS003G035082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G035082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G035082P07AtanDown_exact : rdn q11EdgeS003G035082P07AtanRatio = q11EdgeS003G035082P07AtanDown := by
  have hBridge1 : q11EdgeS003G035082P07AtanRatio = N3.frac (-128252589666634849003) (1840448450552019698006) := rfl
  have hInt2 : 0 < (1840448450552019698006 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-76620028988 : Int) * 1840448450552019698006 ≤ (-128252589666634849003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1366353839670225090600 rfl
  have hInt4 : (-128252589666634849003 : Int) * 1099511627776 < ((-76620028988 : Int)+1) * 1840448450552019698006 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 474094610881794607405 rfl
  have hBridge5 : (rdn q11EdgeS003G035082P07AtanRatio) = N3.frac (-76620028988) 1099511627776 := root129_rdn_cert (-76620028988 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G035082P07AtanDown = N3.frac (-19155007247) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-76620028988 : Int) * 274877906944 = (-19155007247 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G035082P07AtanRatio) = q11EdgeS003G035082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G035082P07AtanUp_exact : rup q11EdgeS003G035082P07AtanRatio = q11EdgeS003G035082P07AtanUp := by
  have hBridge1 : q11EdgeS003G035082P07AtanRatio = N3.frac (-128252589666634849003) (1840448450552019698006) := rfl
  have hInt2 : 0 < (1840448450552019698006 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-76620028987 : Int)-1) * 1840448450552019698006 < (-128252589666634849003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1366353839670225090599 rfl
  have hInt4 : (-128252589666634849003 : Int) * 1099511627776 ≤ (-76620028987 : Int) * 1840448450552019698006 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 474094610881794607406 rfl
  have hBridge5 : (rup q11EdgeS003G035082P07AtanRatio) = N3.frac (-76620028987) 1099511627776 := root129_rup_cert (-76620028987 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G035082P07AtanUp = N3.frac (-76620028987) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-76620028987 : Int) * 1099511627776 = (-76620028987 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G035082P07AtanRatio) = q11EdgeS003G035082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G035082P07AtanH0 : Rat := ((8519224793987297096274849402217703714362346617406795173781565950567526388095721577440722229407558146768838651658536613 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G035082P07AtanH1 : Rat := ((37535121472688587203038925523965548487620926453303091738286652247736624148977328514623853391803 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G035082P07AtanH2 : Rat := ((297898907697138809826380833488084320537662156323026478483631058904378853 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G035082P07AtanH3 : Rat := ((563063876668644972460939594752907271610601784959 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G035082P07AtanH4 : Rat := ((827834272261363954939415 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G035082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G035082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G035082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G035082P07AtanP1 : Rat := ((366914302632622519009 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G035082P07AtanP2 : Rat := ((134626105476383704383549184993292566342081 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G035082P07AtanP3 : Rat := ((49396243607013210348905478521442497571499027430703531019117729 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G035082P07AtanP4 : Rat := ((18124188275738390440198739505335637637858758377441519270220187174245384656711410561 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G035082P07AtanP5 : Rat := ((6650023901974904704959998086645741720071908783127045818542524884658307856293365671645674689053425854049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G035082P07AtanP6 : Rat := ((2439988882483393453674337140237477770646113171323824864833252777174965949112602466930357684744358676235473770367685562117441 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G035082P07AtanH6_exact : hsum (-q11EdgeS003G035082P07AtanDown ^ 2) 6 0 = q11EdgeS003G035082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G035082P07AtanDown = N3.frac (-19155007247) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19155007247 : Int) * (-19155007247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (366914302632622519009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G035082P07AtanDown * q11EdgeS003G035082P07AtanDown) = N3.frac (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P07AtanDown ^ 2) = (q11EdgeS003G035082P07AtanDown * q11EdgeS003G035082P07AtanDown) := pow_two q11EdgeS003G035082P07AtanDown
  have hBridge8 : (q11EdgeS003G035082P07AtanDown ^ 2) = N3.frac (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P07AtanDown ^ 2)) = N3.frac (-366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G035082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G035082P07AtanH5_exact : hsum (-q11EdgeS003G035082P07AtanDown ^ 2) 5 1 = q11EdgeS003G035082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G035082P07AtanDown = N3.frac (-19155007247) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19155007247 : Int) * (-19155007247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (366914302632622519009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G035082P07AtanDown * q11EdgeS003G035082P07AtanDown) = N3.frac (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P07AtanDown ^ 2) = (q11EdgeS003G035082P07AtanDown * q11EdgeS003G035082P07AtanDown) := pow_two q11EdgeS003G035082P07AtanDown
  have hBridge8 : (q11EdgeS003G035082P07AtanDown ^ 2) = N3.frac (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P07AtanDown ^ 2)) = N3.frac (-366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-366914302632622519009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P07AtanDown ^ 2)) * q11EdgeS003G035082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G035082P07AtanDown ^ 2)) * q11EdgeS003G035082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G035082P07AtanDown ^ 2)) * q11EdgeS003G035082P07AtanH6)) = q11EdgeS003G035082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P07AtanDown ^ 2) 5 0 q11EdgeS003G035082P07AtanH6 q11EdgeS003G035082P07AtanH5 q11EdgeS003G035082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fdd2fe80e3c571ce : q11EdgeS003G035082P07AtanH4 = N3.frac (827834272261363954939415) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G035082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P07AtanH4_exact : hsum (-q11EdgeS003G035082P07AtanDown ^ 2) 4 2 = q11EdgeS003G035082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G035082P07AtanDown = N3.frac (-19155007247) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19155007247 : Int) * (-19155007247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (366914302632622519009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G035082P07AtanDown * q11EdgeS003G035082P07AtanDown) = N3.frac (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P07AtanDown ^ 2) = (q11EdgeS003G035082P07AtanDown * q11EdgeS003G035082P07AtanDown) := pow_two q11EdgeS003G035082P07AtanDown
  have hBridge8 : (q11EdgeS003G035082P07AtanDown ^ 2) = N3.frac (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P07AtanDown ^ 2)) = N3.frac (-366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P07AtanH4 = N3.frac (827834272261363954939415) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fdd2fe80e3c571ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-366914302632622519009 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-366914302632622519009 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P07AtanDown ^ 2)) * q11EdgeS003G035082P07AtanH5) = N3.frac (-366914302632622519009) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-366914302632622519009 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827834272261363954939415 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G035082P07AtanDown ^ 2)) * q11EdgeS003G035082P07AtanH5)) = N3.frac (827834272261363954939415) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827834272261363954939415 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827834272261363954939415 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G035082P07AtanDown ^ 2)) * q11EdgeS003G035082P07AtanH5)) = q11EdgeS003G035082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P07AtanDown ^ 2) 4 1 q11EdgeS003G035082P07AtanH5 q11EdgeS003G035082P07AtanH4 q11EdgeS003G035082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5a05c9fa938a8632 : q11EdgeS003G035082P07AtanH3 = N3.frac (563063876668644972460939594752907271610601784959) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G035082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P07AtanH3_exact : hsum (-q11EdgeS003G035082P07AtanDown ^ 2) 3 3 = q11EdgeS003G035082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G035082P07AtanDown = N3.frac (-19155007247) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19155007247 : Int) * (-19155007247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (366914302632622519009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G035082P07AtanDown * q11EdgeS003G035082P07AtanDown) = N3.frac (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P07AtanDown ^ 2) = (q11EdgeS003G035082P07AtanDown * q11EdgeS003G035082P07AtanDown) := pow_two q11EdgeS003G035082P07AtanDown
  have hBridge8 : (q11EdgeS003G035082P07AtanDown ^ 2) = N3.frac (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P07AtanDown ^ 2)) = N3.frac (-366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P07AtanH3 = N3.frac (563063876668644972460939594752907271610601784959) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5a05c9fa938a8632
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P07AtanH4 = N3.frac (827834272261363954939415) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fdd2fe80e3c571ce
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-366914302632622519009 : Int) * (827834272261363954939415 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-303744234702162919734521307013257485280839735 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P07AtanDown ^ 2)) * q11EdgeS003G035082P07AtanH4) = N3.frac (-303744234702162919734521307013257485280839735) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-303744234702162919734521307013257485280839735 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563063876668644972460939594752907271610601784959 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G035082P07AtanDown ^ 2)) * q11EdgeS003G035082P07AtanH4)) = N3.frac (563063876668644972460939594752907271610601784959) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563063876668644972460939594752907271610601784959 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563063876668644972460939594752907271610601784959 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G035082P07AtanDown ^ 2)) * q11EdgeS003G035082P07AtanH4)) = q11EdgeS003G035082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P07AtanDown ^ 2) 3 2 q11EdgeS003G035082P07AtanH4 q11EdgeS003G035082P07AtanH3 q11EdgeS003G035082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_599bf259d1a1a504 : q11EdgeS003G035082P07AtanH2 = N3.frac (297898907697138809826380833488084320537662156323026478483631058904378853) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G035082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P07AtanH2_exact : hsum (-q11EdgeS003G035082P07AtanDown ^ 2) 2 4 = q11EdgeS003G035082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G035082P07AtanDown = N3.frac (-19155007247) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19155007247 : Int) * (-19155007247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (366914302632622519009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G035082P07AtanDown * q11EdgeS003G035082P07AtanDown) = N3.frac (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P07AtanDown ^ 2) = (q11EdgeS003G035082P07AtanDown * q11EdgeS003G035082P07AtanDown) := pow_two q11EdgeS003G035082P07AtanDown
  have hBridge8 : (q11EdgeS003G035082P07AtanDown ^ 2) = N3.frac (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P07AtanDown ^ 2)) = N3.frac (-366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P07AtanH2 = N3.frac (297898907697138809826380833488084320537662156323026478483631058904378853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_599bf259d1a1a504
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P07AtanH3 = N3.frac (563063876668644972460939594752907271610601784959) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5a05c9fa938a8632
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-366914302632622519009 : Int) * (563063876668644972460939594752907271610601784959 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-206596189645496843377405959357868874325300206820677837369154307785631 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P07AtanDown ^ 2)) * q11EdgeS003G035082P07AtanH3) = N3.frac (-206596189645496843377405959357868874325300206820677837369154307785631) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-206596189645496843377405959357868874325300206820677837369154307785631 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297898907697138809826380833488084320537662156323026478483631058904378853 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G035082P07AtanDown ^ 2)) * q11EdgeS003G035082P07AtanH3)) = N3.frac (297898907697138809826380833488084320537662156323026478483631058904378853) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297898907697138809826380833488084320537662156323026478483631058904378853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297898907697138809826380833488084320537662156323026478483631058904378853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G035082P07AtanDown ^ 2)) * q11EdgeS003G035082P07AtanH3)) = q11EdgeS003G035082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P07AtanDown ^ 2) 2 3 q11EdgeS003G035082P07AtanH3 q11EdgeS003G035082P07AtanH2 q11EdgeS003G035082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_69e65837fdf41f18 : q11EdgeS003G035082P07AtanH1 = N3.frac (37535121472688587203038925523965548487620926453303091738286652247736624148977328514623853391803) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G035082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P07AtanH1_exact : hsum (-q11EdgeS003G035082P07AtanDown ^ 2) 1 5 = q11EdgeS003G035082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G035082P07AtanDown = N3.frac (-19155007247) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19155007247 : Int) * (-19155007247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (366914302632622519009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G035082P07AtanDown * q11EdgeS003G035082P07AtanDown) = N3.frac (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P07AtanDown ^ 2) = (q11EdgeS003G035082P07AtanDown * q11EdgeS003G035082P07AtanDown) := pow_two q11EdgeS003G035082P07AtanDown
  have hBridge8 : (q11EdgeS003G035082P07AtanDown ^ 2) = N3.frac (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P07AtanDown ^ 2)) = N3.frac (-366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P07AtanH1 = N3.frac (37535121472688587203038925523965548487620926453303091738286652247736624148977328514623853391803) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_69e65837fdf41f18
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P07AtanH2 = N3.frac (297898907697138809826380833488084320537662156323026478483631058904378853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_599bf259d1a1a504
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-366914302632622519009 : Int) * (297898907697138809826380833488084320537662156323026478483631058904378853 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-109303369972715671201950797839759928610209461643410173469223256332342270649133815645330116677 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P07AtanDown ^ 2)) * q11EdgeS003G035082P07AtanH2) = N3.frac (-109303369972715671201950797839759928610209461643410173469223256332342270649133815645330116677) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-109303369972715671201950797839759928610209461643410173469223256332342270649133815645330116677 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37535121472688587203038925523965548487620926453303091738286652247736624148977328514623853391803 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G035082P07AtanDown ^ 2)) * q11EdgeS003G035082P07AtanH2)) = N3.frac (37535121472688587203038925523965548487620926453303091738286652247736624148977328514623853391803) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37535121472688587203038925523965548487620926453303091738286652247736624148977328514623853391803 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37535121472688587203038925523965548487620926453303091738286652247736624148977328514623853391803 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G035082P07AtanDown ^ 2)) * q11EdgeS003G035082P07AtanH2)) = q11EdgeS003G035082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P07AtanDown ^ 2) 1 4 q11EdgeS003G035082P07AtanH2 q11EdgeS003G035082P07AtanH1 q11EdgeS003G035082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d2d681ce2d6f4841 : q11EdgeS003G035082P07AtanH0 = N3.frac (8519224793987297096274849402217703714362346617406795173781565950567526388095721577440722229407558146768838651658536613) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G035082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P07AtanH0_exact : hsum (-q11EdgeS003G035082P07AtanDown ^ 2) 0 6 = q11EdgeS003G035082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G035082P07AtanDown = N3.frac (-19155007247) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19155007247 : Int) * (-19155007247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (366914302632622519009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G035082P07AtanDown * q11EdgeS003G035082P07AtanDown) = N3.frac (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P07AtanDown ^ 2) = (q11EdgeS003G035082P07AtanDown * q11EdgeS003G035082P07AtanDown) := pow_two q11EdgeS003G035082P07AtanDown
  have hBridge8 : (q11EdgeS003G035082P07AtanDown ^ 2) = N3.frac (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P07AtanDown ^ 2)) = N3.frac (-366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P07AtanH0 = N3.frac (8519224793987297096274849402217703714362346617406795173781565950567526388095721577440722229407558146768838651658536613) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d2d681ce2d6f4841
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P07AtanH1 = N3.frac (37535121472688587203038925523965548487620926453303091738286652247736624148977328514623853391803) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_69e65837fdf41f18
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-366914302632622519009 : Int) * (37535121472688587203038925523965548487620926453303091738286652247736624148977328514623853391803 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-13772172919382308134330219469647650300234418353378120245986339789437733044143095593679806415956396693346722492283227 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P07AtanDown ^ 2)) * q11EdgeS003G035082P07AtanH1) = N3.frac (-13772172919382308134330219469647650300234418353378120245986339789437733044143095593679806415956396693346722492283227) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-13772172919382308134330219469647650300234418353378120245986339789437733044143095593679806415956396693346722492283227 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8519224793987297096274849402217703714362346617406795173781565950567526388095721577440722229407558146768838651658536613 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G035082P07AtanDown ^ 2)) * q11EdgeS003G035082P07AtanH1)) = N3.frac (8519224793987297096274849402217703714362346617406795173781565950567526388095721577440722229407558146768838651658536613) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8519224793987297096274849402217703714362346617406795173781565950567526388095721577440722229407558146768838651658536613 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8519224793987297096274849402217703714362346617406795173781565950567526388095721577440722229407558146768838651658536613 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G035082P07AtanDown ^ 2)) * q11EdgeS003G035082P07AtanH1)) = q11EdgeS003G035082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P07AtanDown ^ 2) 0 5 q11EdgeS003G035082P07AtanH1 q11EdgeS003G035082P07AtanH0 q11EdgeS003G035082P07AtanH1_exact hBridge33
theorem q11EdgeS003G035082P07AtanP0_exact : (q11EdgeS003G035082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G035082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G035082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G035082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1865d2832f9e8cf2 : q11EdgeS003G035082P07AtanP1 = N3.frac (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G035082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P07AtanP1_exact : (q11EdgeS003G035082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G035082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G035082P07AtanP1 = N3.frac (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1865d2832f9e8cf2
  have hBridge2 : q11EdgeS003G035082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G035082P07AtanDown = N3.frac (-19155007247) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19155007247 : Int) * (-19155007247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (366914302632622519009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G035082P07AtanDown * q11EdgeS003G035082P07AtanDown) = N3.frac (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P07AtanDown ^ 2) = (q11EdgeS003G035082P07AtanDown * q11EdgeS003G035082P07AtanDown) := pow_two q11EdgeS003G035082P07AtanDown
  have hBridge10 : (q11EdgeS003G035082P07AtanDown ^ 2) = N3.frac (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (366914302632622519009 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (366914302632622519009 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P07AtanP0 * (q11EdgeS003G035082P07AtanDown ^ 2)) = N3.frac (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (366914302632622519009 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (366914302632622519009 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P07AtanP0 * (q11EdgeS003G035082P07AtanDown ^ 2)) = q11EdgeS003G035082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P07AtanDown ^ 2) 0 q11EdgeS003G035082P07AtanP0 q11EdgeS003G035082P07AtanP1 q11EdgeS003G035082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b53dc222af154a02 : q11EdgeS003G035082P07AtanP2 = N3.frac (134626105476383704383549184993292566342081) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G035082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P07AtanP2_exact : (q11EdgeS003G035082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G035082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G035082P07AtanP2 = N3.frac (134626105476383704383549184993292566342081) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b53dc222af154a02
  have hBridge2 : q11EdgeS003G035082P07AtanP1 = N3.frac (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1865d2832f9e8cf2
  have hBridge3 : q11EdgeS003G035082P07AtanDown = N3.frac (-19155007247) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19155007247 : Int) * (-19155007247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (366914302632622519009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G035082P07AtanDown * q11EdgeS003G035082P07AtanDown) = N3.frac (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P07AtanDown ^ 2) = (q11EdgeS003G035082P07AtanDown * q11EdgeS003G035082P07AtanDown) := pow_two q11EdgeS003G035082P07AtanDown
  have hBridge10 : (q11EdgeS003G035082P07AtanDown ^ 2) = N3.frac (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (366914302632622519009 : Int) * (366914302632622519009 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (134626105476383704383549184993292566342081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P07AtanP1 * (q11EdgeS003G035082P07AtanDown ^ 2)) = N3.frac (134626105476383704383549184993292566342081) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (134626105476383704383549184993292566342081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (134626105476383704383549184993292566342081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P07AtanP1 * (q11EdgeS003G035082P07AtanDown ^ 2)) = q11EdgeS003G035082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P07AtanDown ^ 2) 1 q11EdgeS003G035082P07AtanP1 q11EdgeS003G035082P07AtanP2 q11EdgeS003G035082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_111cf6db02e3d5e1 : q11EdgeS003G035082P07AtanP3 = N3.frac (49396243607013210348905478521442497571499027430703531019117729) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G035082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P07AtanP3_exact : (q11EdgeS003G035082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G035082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G035082P07AtanP3 = N3.frac (49396243607013210348905478521442497571499027430703531019117729) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_111cf6db02e3d5e1
  have hBridge2 : q11EdgeS003G035082P07AtanP2 = N3.frac (134626105476383704383549184993292566342081) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b53dc222af154a02
  have hBridge3 : q11EdgeS003G035082P07AtanDown = N3.frac (-19155007247) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19155007247 : Int) * (-19155007247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (366914302632622519009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G035082P07AtanDown * q11EdgeS003G035082P07AtanDown) = N3.frac (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P07AtanDown ^ 2) = (q11EdgeS003G035082P07AtanDown * q11EdgeS003G035082P07AtanDown) := pow_two q11EdgeS003G035082P07AtanDown
  have hBridge10 : (q11EdgeS003G035082P07AtanDown ^ 2) = N3.frac (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (134626105476383704383549184993292566342081 : Int) * (366914302632622519009 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (49396243607013210348905478521442497571499027430703531019117729 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P07AtanP2 * (q11EdgeS003G035082P07AtanDown ^ 2)) = N3.frac (49396243607013210348905478521442497571499027430703531019117729) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49396243607013210348905478521442497571499027430703531019117729 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (49396243607013210348905478521442497571499027430703531019117729 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P07AtanP2 * (q11EdgeS003G035082P07AtanDown ^ 2)) = q11EdgeS003G035082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P07AtanDown ^ 2) 2 q11EdgeS003G035082P07AtanP2 q11EdgeS003G035082P07AtanP3 q11EdgeS003G035082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d0b5144a3c2a3ccb : q11EdgeS003G035082P07AtanP4 = N3.frac (18124188275738390440198739505335637637858758377441519270220187174245384656711410561) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G035082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P07AtanP4_exact : (q11EdgeS003G035082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G035082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G035082P07AtanP4 = N3.frac (18124188275738390440198739505335637637858758377441519270220187174245384656711410561) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d0b5144a3c2a3ccb
  have hBridge2 : q11EdgeS003G035082P07AtanP3 = N3.frac (49396243607013210348905478521442497571499027430703531019117729) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_111cf6db02e3d5e1
  have hBridge3 : q11EdgeS003G035082P07AtanDown = N3.frac (-19155007247) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19155007247 : Int) * (-19155007247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (366914302632622519009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G035082P07AtanDown * q11EdgeS003G035082P07AtanDown) = N3.frac (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P07AtanDown ^ 2) = (q11EdgeS003G035082P07AtanDown * q11EdgeS003G035082P07AtanDown) := pow_two q11EdgeS003G035082P07AtanDown
  have hBridge10 : (q11EdgeS003G035082P07AtanDown ^ 2) = N3.frac (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49396243607013210348905478521442497571499027430703531019117729 : Int) * (366914302632622519009 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (18124188275738390440198739505335637637858758377441519270220187174245384656711410561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P07AtanP3 * (q11EdgeS003G035082P07AtanDown ^ 2)) = N3.frac (18124188275738390440198739505335637637858758377441519270220187174245384656711410561) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18124188275738390440198739505335637637858758377441519270220187174245384656711410561 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (18124188275738390440198739505335637637858758377441519270220187174245384656711410561 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P07AtanP3 * (q11EdgeS003G035082P07AtanDown ^ 2)) = q11EdgeS003G035082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P07AtanDown ^ 2) 3 q11EdgeS003G035082P07AtanP3 q11EdgeS003G035082P07AtanP4 q11EdgeS003G035082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1e58a5b2c557004b : q11EdgeS003G035082P07AtanP5 = N3.frac (6650023901974904704959998086645741720071908783127045818542524884658307856293365671645674689053425854049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G035082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P07AtanP5_exact : (q11EdgeS003G035082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G035082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G035082P07AtanP5 = N3.frac (6650023901974904704959998086645741720071908783127045818542524884658307856293365671645674689053425854049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1e58a5b2c557004b
  have hBridge2 : q11EdgeS003G035082P07AtanP4 = N3.frac (18124188275738390440198739505335637637858758377441519270220187174245384656711410561) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d0b5144a3c2a3ccb
  have hBridge3 : q11EdgeS003G035082P07AtanDown = N3.frac (-19155007247) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19155007247 : Int) * (-19155007247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (366914302632622519009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G035082P07AtanDown * q11EdgeS003G035082P07AtanDown) = N3.frac (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P07AtanDown ^ 2) = (q11EdgeS003G035082P07AtanDown * q11EdgeS003G035082P07AtanDown) := pow_two q11EdgeS003G035082P07AtanDown
  have hBridge10 : (q11EdgeS003G035082P07AtanDown ^ 2) = N3.frac (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18124188275738390440198739505335637637858758377441519270220187174245384656711410561 : Int) * (366914302632622519009 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (6650023901974904704959998086645741720071908783127045818542524884658307856293365671645674689053425854049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P07AtanP4 * (q11EdgeS003G035082P07AtanDown ^ 2)) = N3.frac (6650023901974904704959998086645741720071908783127045818542524884658307856293365671645674689053425854049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6650023901974904704959998086645741720071908783127045818542524884658307856293365671645674689053425854049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (6650023901974904704959998086645741720071908783127045818542524884658307856293365671645674689053425854049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P07AtanP4 * (q11EdgeS003G035082P07AtanDown ^ 2)) = q11EdgeS003G035082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P07AtanDown ^ 2) 4 q11EdgeS003G035082P07AtanP4 q11EdgeS003G035082P07AtanP5 q11EdgeS003G035082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bc16e0703f5748a4 : q11EdgeS003G035082P07AtanP6 = N3.frac (2439988882483393453674337140237477770646113171323824864833252777174965949112602466930357684744358676235473770367685562117441) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G035082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P07AtanP6_exact : (q11EdgeS003G035082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G035082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G035082P07AtanP6 = N3.frac (2439988882483393453674337140237477770646113171323824864833252777174965949112602466930357684744358676235473770367685562117441) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_bc16e0703f5748a4
  have hBridge2 : q11EdgeS003G035082P07AtanP5 = N3.frac (6650023901974904704959998086645741720071908783127045818542524884658307856293365671645674689053425854049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1e58a5b2c557004b
  have hBridge3 : q11EdgeS003G035082P07AtanDown = N3.frac (-19155007247) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19155007247 : Int) * (-19155007247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (366914302632622519009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G035082P07AtanDown * q11EdgeS003G035082P07AtanDown) = N3.frac (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P07AtanDown ^ 2) = (q11EdgeS003G035082P07AtanDown * q11EdgeS003G035082P07AtanDown) := pow_two q11EdgeS003G035082P07AtanDown
  have hBridge10 : (q11EdgeS003G035082P07AtanDown ^ 2) = N3.frac (366914302632622519009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6650023901974904704959998086645741720071908783127045818542524884658307856293365671645674689053425854049 : Int) * (366914302632622519009 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (2439988882483393453674337140237477770646113171323824864833252777174965949112602466930357684744358676235473770367685562117441 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P07AtanP5 * (q11EdgeS003G035082P07AtanDown ^ 2)) = N3.frac (2439988882483393453674337140237477770646113171323824864833252777174965949112602466930357684744358676235473770367685562117441) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2439988882483393453674337140237477770646113171323824864833252777174965949112602466930357684744358676235473770367685562117441 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (2439988882483393453674337140237477770646113171323824864833252777174965949112602466930357684744358676235473770367685562117441 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P07AtanP5 * (q11EdgeS003G035082P07AtanDown ^ 2)) = q11EdgeS003G035082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P07AtanDown ^ 2) 5 q11EdgeS003G035082P07AtanP5 q11EdgeS003G035082P07AtanP6 q11EdgeS003G035082P07AtanP5_exact hBridge19
def q11EdgeS003G035082P07AtanSeries : QI := ⟨((-160289628142082408237147246676598612286969844231997606585851330214885083289485563409334142710268456605167417892871703409168618582999218598956334401877703 : Rat) / (45045 * 2 ^ 494)), ((-160289628139986695521277172361959349037578848470916136726980507931436944220587595968829620450244878497006204813288617742140969334942767317035664524544313 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G035082P07AtanShifted : QI := ⟨((86585056896732067554075854152461433289399562377892132170793601884096876404107751344110187562388238927061765806278066629311470529523855416011663042292520285832401840617 : Rat) / (4295825958251953125 * 2 ^ 494)), ((17317011379386386058692939894224193834403051910214904046051936529935807337800415169848578439023672335685483857791360924107626121229047418871353339749811973667670787179 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS003G035082P07AtanPositive : QI := ⟨((51709259065187066801343458957246152786065543159229056614309658405340156070504936721098661996159040193874476584983689162897956972711365863663436019756005153987730799509 : Rat) / (859165191650390625 * 2 ^ 494)), ((258546295326135196747204727319335486297807350838202930320408479068348125211563154401612927660206076395412405067069800960723432472306052882039826365115264890035401725463 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G035082P07AtanValue : QI := ⟨((323454813477 : Rat) / 274877906944), ((646909626955 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_8b3bc0f80e40f4cc : q11EdgeS003G035082P07AtanSeries.lo = N3.frac (-160289628142082408237147246676598612286969844231997606585851330214885083289485563409334142710268456605167417892871703409168618582999218598956334401877703) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G035082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ac14a7a26209b919 : q11EdgeS003G035082P07AtanSeries.hi = N3.frac (-160289628139986695521277172361959349037578848470916136726980507931436944220587595968829620450244878497006204813288617742140969334942767317035664524544313) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G035082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P07AtanSeries_exact : atser q11EdgeS003G035082P07AtanRatio = q11EdgeS003G035082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G035082P07AtanRatio q11EdgeS003G035082P07AtanDown q11EdgeS003G035082P07AtanUp q11EdgeS003G035082P07AtanH0 q11EdgeS003G035082P07AtanP6 q11EdgeS003G035082P07AtanSeries
    q11EdgeS003G035082P07AtanDown_exact q11EdgeS003G035082P07AtanUp_exact q11EdgeS003G035082P07AtanH0_exact q11EdgeS003G035082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P07AtanDown = N3.frac (-19155007247) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G035082P07AtanUp = N3.frac (-76620028987) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G035082P07AtanH0 = N3.frac (8519224793987297096274849402217703714362346617406795173781565950567526388095721577440722229407558146768838651658536613) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d2d681ce2d6f4841
  have hBridge7 : q11EdgeS003G035082P07AtanP6 = N3.frac (2439988882483393453674337140237477770646113171323824864833252777174965949112602466930357684744358676235473770367685562117441) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_bc16e0703f5748a4
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-19155007247 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19155007246 rfl
  have hBridge11 : q11EdgeS003G035082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-19155007247 : Int) * (8519224793987297096274849402217703714362346617406795173781565950567526388095721577440722229407558146768838651658536613 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-163185812667648757905086797003313732520309567440353097900830520178129411726837281345571306017215772817930994006292977391429834411 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G035082P07AtanDown * q11EdgeS003G035082P07AtanH0) = N3.frac (-163185812667648757905086797003313732520309567440353097900830520178129411726837281345571306017215772817930994006292977391429834411) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G035082P07AtanDown) = N3.frac (19155007247) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-19155007247) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (19155007247 : Int) * (2439988882483393453674337140237477770646113171323824864833252777174965949112602466930357684744358676235473770367685562117441 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (46738004726568832962284286699170141997727701669090017869639752393369348942230133473081079295580331785657826749871430796976851020094927 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G035082P07AtanDown) * q11EdgeS003G035082P07AtanP6) = N3.frac (46738004726568832962284286699170141997727701669090017869639752393369348942230133473081079295580331785657826749871430796976851020094927) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (46738004726568832962284286699170141997727701669090017869639752393369348942230133473081079295580331785657826749871430796976851020094927 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (46738004726568832962284286699170141997727701669090017869639752393369348942230133473081079295580331785657826749871430796976851020094927 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G035082P07AtanDown) * q11EdgeS003G035082P07AtanP6) / (13 : Rat)) = N3.frac (46738004726568832962284286699170141997727701669090017869639752393369348942230133473081079295580331785657826749871430796976851020094927) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-163185812667648757905086797003313732520309567440353097900830520178129411726837281345571306017215772817930994006292977391429834411 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (46738004726568832962284286699170141997727701669090017869639752393369348942230133473081079295580331785657826749871430796976851020094927 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-160289628142082408237147246676598612286969844231997606585851330214885083289485563409334142710268456605167417892871703409168618582999218598956334401877703 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G035082P07AtanDown * q11EdgeS003G035082P07AtanH0) - (((-q11EdgeS003G035082P07AtanDown) * q11EdgeS003G035082P07AtanP6) / (13 : Rat))) = N3.frac (-160289628142082408237147246676598612286969844231997606585851330214885083289485563409334142710268456605167417892871703409168618582999218598956334401877703) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-163185812667648757905086797003313732520309567440353097900830520178129411726837281345571306017215772817930994006292977391429834411 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (46738004726568832962284286699170141997727701669090017869639752393369348942230133473081079295580331785657826749871430796976851020094927 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-160289628142082084342774491554586183656863018982913562332878763421061246686001477359745973055443488153287899521172428800429241973983795549378765144033593 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G035082P07AtanDown * q11EdgeS003G035082P07AtanH0) + (((-q11EdgeS003G035082P07AtanDown) * q11EdgeS003G035082P07AtanP6) / (13 : Rat))) = N3.frac (-160289628142082084342774491554586183656863018982913562332878763421061246686001477359745973055443488153287899521172428800429241973983795549378765144033593) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-76620028987 : Int) * 274877906944 - (-19155007247 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G035082P07AtanUp - q11EdgeS003G035082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-160289628142082084342774491554586183656863018982913562332878763421061246686001477359745973055443488153287899521172428800429241973983795549378765144033593 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-160289628139986695521277172361959349037578848470916136726980507931436944220587595968829620450244878497006204813288617742140969334942767317035664524544313 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G035082P07AtanDown * q11EdgeS003G035082P07AtanH0) + (((-q11EdgeS003G035082P07AtanDown) * q11EdgeS003G035082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G035082P07AtanUp - q11EdgeS003G035082P07AtanDown)) = N3.frac (-160289628139986695521277172361959349037578848470916136726980507931436944220587595968829620450244878497006204813288617742140969334942767317035664524544313) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G035082P07AtanSeries.lo = N3.frac (-160289628142082408237147246676598612286969844231997606585851330214885083289485563409334142710268456605167417892871703409168618582999218598956334401877703) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8b3bc0f80e40f4cc
  have hBridge53 : q11EdgeS003G035082P07AtanSeries.hi = N3.frac (-160289628139986695521277172361959349037578848470916136726980507931436944220587595968829620450244878497006204813288617742140969334942767317035664524544313) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ac14a7a26209b919
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-160289628142082408237147246676598612286969844231997606585851330214885083289485563409334142710268456605167417892871703409168618582999218598956334401877703 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-160289628142082408237147246676598612286969844231997606585851330214885083289485563409334142710268456605167417892871703409168618582999218598956334401877703 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G035082P07AtanDown * q11EdgeS003G035082P07AtanH0) - (((-q11EdgeS003G035082P07AtanDown) * q11EdgeS003G035082P07AtanP6) / (13 : Rat))) = q11EdgeS003G035082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-160289628139986695521277172361959349037578848470916136726980507931436944220587595968829620450244878497006204813288617742140969334942767317035664524544313 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-160289628139986695521277172361959349037578848470916136726980507931436944220587595968829620450244878497006204813288617742140969334942767317035664524544313 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G035082P07AtanDown * q11EdgeS003G035082P07AtanH0) + (((-q11EdgeS003G035082P07AtanDown) * q11EdgeS003G035082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G035082P07AtanUp - q11EdgeS003G035082P07AtanDown)) = q11EdgeS003G035082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_1bd7cbb253dc2f27 : q11EdgeS003G035082P07AtanShifted.lo = N3.frac (86585056896732067554075854152461433289399562377892132170793601884096876404107751344110187562388238927061765806278066629311470529523855416011663042292520285832401840617) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G035082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_11e69d00b418f93a : q11EdgeS003G035082P07AtanShifted.hi = N3.frac (17317011379386386058692939894224193834403051910214904046051936529935807337800415169848578439023672335685483857791360924107626121229047418871353339749811973667670787179) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G035082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P07AtanShifted_exact : atanS q11EdgeS003G035082P07AtanReduced = q11EdgeS003G035082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G035082P07AtanReduced q11EdgeS003G035082P07AtanRatio q11EdgeS003G035082P07AtanIndex q11EdgeS003G035082P07AtanSeries q11EdgeS003G035082P07AtanShifted
    q11EdgeS003G035082P07AtanIndex_exact q11EdgeS003G035082P07AtanRatio_exact q11EdgeS003G035082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G035082P07AtanSeries.lo = N3.frac (-160289628142082408237147246676598612286969844231997606585851330214885083289485563409334142710268456605167417892871703409168618582999218598956334401877703) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8b3bc0f80e40f4cc
  have hBridge9 : q11EdgeS003G035082P07AtanSeries.hi = N3.frac (-160289628139986695521277172361959349037578848470916136726980507931436944220587595968829620450244878497006204813288617742140969334942767317035664524544313) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ac14a7a26209b919
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-160289628142082408237147246676598612286969844231997606585851330214885083289485563409334142710268456605167417892871703409168618582999218598956334401877703 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (86585056896732067554075854152461433289399562377892132170793601884096876404107751344110187562388238927061765806278066629311470529523855416011663042292520285832401840617 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G035082P07AtanSeries.lo) = N3.frac (86585056896732067554075854152461433289399562377892132170793601884096876404107751344110187562388238927061765806278066629311470529523855416011663042292520285832401840617) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-160289628139986695521277172361959349037578848470916136726980507931436944220587595968829620450244878497006204813288617742140969334942767317035664524544313 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (17317011379386386058692939894224193834403051910214904046051936529935807337800415169848578439023672335685483857791360924107626121229047418871353339749811973667670787179 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G035082P07AtanSeries.hi) = N3.frac (17317011379386386058692939894224193834403051910214904046051936529935807337800415169848578439023672335685483857791360924107626121229047418871353339749811973667670787179) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G035082P07AtanShifted.lo = N3.frac (86585056896732067554075854152461433289399562377892132170793601884096876404107751344110187562388238927061765806278066629311470529523855416011663042292520285832401840617) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1bd7cbb253dc2f27
  have hBridge21 : q11EdgeS003G035082P07AtanShifted.hi = N3.frac (17317011379386386058692939894224193834403051910214904046051936529935807337800415169848578439023672335685483857791360924107626121229047418871353339749811973667670787179) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_11e69d00b418f93a
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (86585056896732067554075854152461433289399562377892132170793601884096876404107751344110187562388238927061765806278066629311470529523855416011663042292520285832401840617 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (86585056896732067554075854152461433289399562377892132170793601884096876404107751344110187562388238927061765806278066629311470529523855416011663042292520285832401840617 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G035082P07AtanSeries.lo) = q11EdgeS003G035082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (17317011379386386058692939894224193834403051910214904046051936529935807337800415169848578439023672335685483857791360924107626121229047418871353339749811973667670787179 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (17317011379386386058692939894224193834403051910214904046051936529935807337800415169848578439023672335685483857791360924107626121229047418871353339749811973667670787179 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G035082P07AtanSeries.hi) = q11EdgeS003G035082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G035082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a5cfa9dba408cb25 : q11EdgeS003G035082P07AtanPositive.lo = N3.frac (51709259065187066801343458957246152786065543159229056614309658405340156070504936721098661996159040193874476584983689162897956972711365863663436019756005153987730799509) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G035082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d8dbe00b461c4a44 : q11EdgeS003G035082P07AtanPositive.hi = N3.frac (258546295326135196747204727319335486297807350838202930320408479068348125211563154401612927660206076395412405067069800960723432472306052882039826365115264890035401725463) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G035082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P07AtanPositive_exact : atanP q11EdgeS003G035082P07AtanMagnitude = q11EdgeS003G035082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G035082P07AtanMagnitude q11EdgeS003G035082P07AtanReduced q11EdgeS003G035082P07AtanShifted q11EdgeS003G035082P07AtanPositive
    q11EdgeS003G035082P07AtanReduced_exact q11EdgeS003G035082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P07AtanMagnitude = N3.frac (761829898154134849003) (316788654243750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (316788654243750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316788654243749999999 rfl
  have hInt7 : (1 : Int) * 316788654243750000000 < (761829898154134849003 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 445041243910384849002 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G035082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G035082P07AtanShifted.lo = N3.frac (86585056896732067554075854152461433289399562377892132170793601884096876404107751344110187562388238927061765806278066629311470529523855416011663042292520285832401840617) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1bd7cbb253dc2f27
  have hBridge24 : q11EdgeS003G035082P07AtanShifted.hi = N3.frac (17317011379386386058692939894224193834403051910214904046051936529935807337800415169848578439023672335685483857791360924107626121229047418871353339749811973667670787179) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_11e69d00b418f93a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) - (17317011379386386058692939894224193834403051910214904046051936529935807337800415169848578439023672335685483857791360924107626121229047418871353339749811973667670787179 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (51709259065187066801343458957246152786065543159229056614309658405340156070504936721098661996159040193874476584983689162897956972711365863663436019756005153987730799509 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G035082P07AtanShifted.hi) = N3.frac (51709259065187066801343458957246152786065543159229056614309658405340156070504936721098661996159040193874476584983689162897956972711365863663436019756005153987730799509) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (86585056896732067554075854152461433289399562377892132170793601884096876404107751344110187562388238927061765806278066629311470529523855416011663042292520285832401840617 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (258546295326135196747204727319335486297807350838202930320408479068348125211563154401612927660206076395412405067069800960723432472306052882039826365115264890035401725463 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G035082P07AtanShifted.lo) = N3.frac (258546295326135196747204727319335486297807350838202930320408479068348125211563154401612927660206076395412405067069800960723432472306052882039826365115264890035401725463) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G035082P07AtanPositive.lo = N3.frac (51709259065187066801343458957246152786065543159229056614309658405340156070504936721098661996159040193874476584983689162897956972711365863663436019756005153987730799509) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a5cfa9dba408cb25
  have hBridge46 : q11EdgeS003G035082P07AtanPositive.hi = N3.frac (258546295326135196747204727319335486297807350838202930320408479068348125211563154401612927660206076395412405067069800960723432472306052882039826365115264890035401725463) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d8dbe00b461c4a44
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (51709259065187066801343458957246152786065543159229056614309658405340156070504936721098661996159040193874476584983689162897956972711365863663436019756005153987730799509 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (51709259065187066801343458957246152786065543159229056614309658405340156070504936721098661996159040193874476584983689162897956972711365863663436019756005153987730799509 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G035082P07AtanShifted.hi) = q11EdgeS003G035082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (258546295326135196747204727319335486297807350838202930320408479068348125211563154401612927660206076395412405067069800960723432472306052882039826365115264890035401725463 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (258546295326135196747204727319335486297807350838202930320408479068348125211563154401612927660206076395412405067069800960723432472306052882039826365115264890035401725463 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G035082P07AtanShifted.lo) = q11EdgeS003G035082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G035082P07AtanValue_exact : atanI q11EdgeS003G035082P07AtanArgument = q11EdgeS003G035082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G035082P07AtanArgument q11EdgeS003G035082P07AtanMagnitude q11EdgeS003G035082P07AtanPositive q11EdgeS003G035082P07AtanValue
    q11EdgeS003G035082P07AtanMagnitude_exact q11EdgeS003G035082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P07AtanArgument = N3.frac (761829898154134849003) (316788654243750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (316788654243750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316788654243749999999 rfl
  have hInt7 : (0 : Int) * 316788654243750000000 ≤ (761829898154134849003 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 761829898154134849003 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G035082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082P07AtanPositive.lo = N3.frac (51709259065187066801343458957246152786065543159229056614309658405340156070504936721098661996159040193874476584983689162897956972711365863663436019756005153987730799509) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a5cfa9dba408cb25
  have hBridge10 : q11EdgeS003G035082P07AtanPositive.hi = N3.frac (258546295326135196747204727319335486297807350838202930320408479068348125211563154401612927660206076395412405067069800960723432472306052882039826365115264890035401725463) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d8dbe00b461c4a44
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1293819253908 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (51709259065187066801343458957246152786065543159229056614309658405340156070504936721098661996159040193874476584983689162897956972711365863663436019756005153987730799509 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1148792344587045609749858440384902784826247496869453762343290116266740016381740500469973454248560403310957372974119981157248691752419479569626927295428900630491561984 rfl
  have hInt13 : (51709259065187066801343458957246152786065543159229056614309658405340156070504936721098661996159040193874476584983689162897956972711365863663436019756005153987730799509 : Int) * 1099511627776 < ((1293819253908 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 42794696233220413784807656314625464790938003545737929203422561523209781850848366486504772924656125796968543912139555433944455703395562024062198378304571099369508438015 rfl
  have hBridge14 : (rdn q11EdgeS003G035082P07AtanPositive.lo) = N3.frac (1293819253908) 1099511627776 := root129_rdn_cert (1293819253908 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1293819253910 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (258546295326135196747204727319335486297807350838202930320408479068348125211563154401612927660206076395412405067069800960723432472306052882039826365115264890035401725463 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5777925959007135220914015766962647668523929294382768784381242893765381993077626663315495779141614255076239838934620748106501407844648372196603156246193429902197260287 rfl
  have hInt17 : (258546295326135196747204727319335486297807350838202930320408479068348125211563154401612927660206076395412405067069800960723432472306052882039826365115264890035401725463 : Int) * 1099511627776 ≤ (1293819253910 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 213939516930030161751873558008089190210297325918654146044448015303617227343072908271558236115381816746321266586633756327402020567895259145962523371753806570097802739712 rfl
  have hBridge18 : (rup q11EdgeS003G035082P07AtanPositive.hi) = N3.frac (1293819253910) 1099511627776 := root129_rup_cert (1293819253910 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G035082P07AtanValue.lo = N3.frac (323454813477) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G035082P07AtanValue.hi = N3.frac (646909626955) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1293819253908 : Int) * 274877906944 = (323454813477 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G035082P07AtanPositive.lo) = q11EdgeS003G035082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1293819253910 : Int) * 549755813888 = (646909626955 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G035082P07AtanPositive.hi) = q11EdgeS003G035082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G035082P07 : EV := ⟨⟨((-358760019883 : Rat) / 1099511627776), ((-179380009939 : Rat) / 549755813888)⟩, ⟨((505529529875 : Rat) / 2199023255552), ((63191191235 : Rat) / 274877906944)⟩, ⟨((323454813477 : Rat) / 274877906944), ((646909626955 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G035082P07AtU_exact : edge q11EdgeS003G035082P07U q11EdgeS003G035082Y = q11EdgeS003G035082P07 := by
  refine q11Edge082_exact q11EdgeS003G035082P07U q11EdgeS003G035082Y q11EdgeS003G035082P07LogArgument q11EdgeS003G035082P07AtanArgument q11EdgeS003G035082P07LogValue q11EdgeS003G035082P07AtanValue q11EdgeS003G035082P07
    q11EdgeS003G035082P07LogArgument_exact q11EdgeS003G035082P07AtanArgument_exact q11EdgeS003G035082P07LogValue_exact q11EdgeS003G035082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P07U = N3.frac (761829898154134849003) (655618806340860375625) := rfl
  have hBridge5 : q11EdgeS003G035082Y = N3.frac (506861846790000000) (1048990090145376601) := rfl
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
  have hInt17 : 0 < (655618806340860375625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 655618806340860375624 rfl
  have hInt18 : (0 : Int) * 655618806340860375625 ≤ (761829898154134849003 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 761829898154134849003 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G035082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1048990090145376601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048990090145376600 rfl
  have hInt22 : (0 : Int) * 1048990090145376601 ≤ (506861846790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 506861846790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G035082P07LogValue.lo = N3.frac (505529529875) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G035082P07LogValue.hi = N3.frac (63191191235) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (505529529875 : Int) * (2199023255552 : Int) = (505529529875 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P07LogValue.lo) = N3.frac (505529529875) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (63191191235 : Int) * (274877906944 : Int) = (63191191235 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P07LogValue.hi) = N3.frac (63191191235) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G035082P07AtanValue.lo = N3.frac (323454813477) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G035082P07AtanValue.hi = N3.frac (646909626955) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((505529529875 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1693493725677 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1693493725677) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (655618806340860375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1441721001920795003807565086720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (761829898154134849003 : Int) * (-1693493725677 : Int) * (1441721001920795003807565086720000 : Int) = (-1290154152557175290640752298950031 : Int) * 655618806340860375625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1290154152557175290640752298950031) (1441721001920795003807565086720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2252689065501242193449320448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (506861846790000000 : Int) * (323454813477 : Int) * (2252689065501242193449320448 : Int) = (1280835188375525009287734375 : Int) * 1048990090145376601 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G035082Y * q11EdgeS003G035082P07AtanValue.lo) = N3.frac (1280835188375525009287734375) (2252689065501242193449320448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1441721001920795003807565086720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2252689065501242193449320448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1441721001920795003807565086720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1290154152557175290640752298950031 : Int) * 2252689065501242193449320448 + (1280835188375525009287734375 : Int) * 1441721001920795003807565086720000) * (1441721001920795003807565086720000 : Int) = (-470419631996839284696602298950031 : Int) * 1441721001920795003807565086720000 * 2252689065501242193449320448 := rfl
  have hBridge57 : ((q11EdgeS003G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P07AtanValue.lo)) = N3.frac (-470419631996839284696602298950031) (1441721001920795003807565086720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((63191191235 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-211686715709 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P07LogValue.hi) - (1 : Rat)) = N3.frac (-211686715709) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (655618806340860375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (180215125240099375475945635840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (761829898154134849003 : Int) * (-211686715709 : Int) * (180215125240099375475945635840000 : Int) = (-161269269069170767643747703088127 : Int) * 655618806340860375625 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P07LogValue.hi) - (1 : Rat))) = N3.frac (-161269269069170767643747703088127) (180215125240099375475945635840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4505378131002484386898640896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (506861846790000000 : Int) * (646909626955 : Int) * (4505378131002484386898640896 : Int) = (2561670376755009876753515625 : Int) * 1048990090145376601 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G035082Y * q11EdgeS003G035082P07AtanValue.hi) = N3.frac (2561670376755009876753515625) (4505378131002484386898640896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (180215125240099375475945635840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4505378131002484386898640896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (180215125240099375475945635840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-161269269069170767643747703088127 : Int) * 4505378131002484386898640896 + (2561670376755009876753515625 : Int) * 180215125240099375475945635840000) * (180215125240099375475945635840000 : Int) = (-58802453998970372573607078088127 : Int) * 180215125240099375475945635840000 * 4505378131002484386898640896 := rfl
  have hBridge77 : ((q11EdgeS003G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P07AtanValue.hi)) = N3.frac (-58802453998970372573607078088127) (180215125240099375475945635840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1441721001920795003807565086720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-358760019883 : Int) * 1441721001920795003807565086720000 ≤ (-470419631996839284696602298950031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211441553344431202431458758098944 rfl
  have hInt80 : (-470419631996839284696602298950031 : Int) * 1099511627776 < ((-358760019883 : Int)+1) * 1441721001920795003807565086720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1230279448576363801376106328621055 rfl
  have hBridge81 : (rdn ((q11EdgeS003G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P07AtanValue.lo))) = N3.frac (-358760019883) 1099511627776 := root129_rdn_cert (-358760019883 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (180215125240099375475945635840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-358760019878 : Int)-1) * 180215125240099375475945635840000 < (-58802453998970372573607078088127 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3251617281836595770035114344447 rfl
  have hInt84 : (-58802453998970372573607078088127 : Int) * 1099511627776 ≤ (-358760019878 : Int) * 180215125240099375475945635840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176963507958262779705910521495552 rfl
  have hBridge85 : (rup ((q11EdgeS003G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P07AtanValue.hi))) = N3.frac (-358760019878) 1099511627776 := root129_rup_cert (-358760019878 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G035082P07.g.lo = N3.frac (-358760019883) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-358760019883 : Int) * 1099511627776 = (-358760019883 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P07AtanValue.lo))) = q11EdgeS003G035082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G035082P07.g.hi = N3.frac (-179380009939) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-358760019878 : Int) * 549755813888 = (-179380009939 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P07AtanValue.hi))) = q11EdgeS003G035082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G035082P07.l.lo = N3.frac (505529529875) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (505529529875 : Int) * 2199023255552 = (505529529875 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P07LogValue.lo) = q11EdgeS003G035082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G035082P07.l.hi = N3.frac (63191191235) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (63191191235 : Int) * 274877906944 = (63191191235 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P07LogValue.hi) = q11EdgeS003G035082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G035082P07.a.lo = N3.frac (323454813477) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (323454813477 : Int) * 274877906944 = (323454813477 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G035082P07AtanValue.lo = q11EdgeS003G035082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G035082P07.a.hi = N3.frac (646909626955) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (646909626955 : Int) * 549755813888 = (646909626955 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G035082P07AtanValue.hi = q11EdgeS003G035082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G035082P07_exact : edge (q11EdgeS003G035082X - pinnedEdge 7) q11EdgeS003G035082Y = q11EdgeS003G035082P07 := by
  rw [q11EdgeS003G035082P07U_exact]
  exact q11EdgeS003G035082P07AtU_exact

end Li2Lean.P0.Q11Data
end
