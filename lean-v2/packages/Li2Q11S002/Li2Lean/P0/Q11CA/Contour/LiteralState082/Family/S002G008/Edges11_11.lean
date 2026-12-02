/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G008.Coordinates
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
def q11EdgeS002G008082F02U : Rat := ((24586300364271764279101 : Rat) / 5023108504669233245000)
def q11EdgeS002G008082F02LogArgument : Rat := ((605092082148869519184962583608923286225368201 : Rat) / 25231619049680380424685904096213230025000000)
def q11EdgeS002G008082F02AtanArgument : Rat := ((24586300364271764279101 : Rat) / 778406414850000000000)
theorem q11EdgeS002G008082F02U_exact : q11EdgeS002G008082X + frequencyEdge 2 = q11EdgeS002G008082F02U := by
  have hBridge1 : q11EdgeS002G008082X = N3.frac (12028529102598681166601) (5023108504669233245000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12028529102598681166601 : Int) * 2 + (5 : Int) * 5023108504669233245000) * (5023108504669233245000 : Int) = (24586300364271764279101 : Int) * 5023108504669233245000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G008082X + frequencyEdge 2) = N3.frac (24586300364271764279101) (5023108504669233245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G008082F02U = N3.frac (24586300364271764279101) (5023108504669233245000) := rfl
  have hInt9 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24586300364271764279101 : Int) * 5023108504669233245000 = (24586300364271764279101 : Int) * 5023108504669233245000 := rfl
  have hBridge12 : (q11EdgeS002G008082X + frequencyEdge 2) = q11EdgeS002G008082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G008082F02LogArgument_exact : q11EdgeS002G008082F02U ^ 2 + q11EdgeS002G008082Y ^ 2 = q11EdgeS002G008082F02LogArgument := by
  have hBridge1 : q11EdgeS002G008082F02U = N3.frac (24586300364271764279101) (5023108504669233245000) := rfl
  have hInt2 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24586300364271764279101 : Int) * (24586300364271764279101 : Int) * (25231619049680380424685904096213230025000000 : Int) = (604486165602189888884440083608923286225368201 : Int) * 5023108504669233245000 * 5023108504669233245000 := rfl
  have hBridge6 : (q11EdgeS002G008082F02U * q11EdgeS002G008082F02U) = N3.frac (604486165602189888884440083608923286225368201) (25231619049680380424685904096213230025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F02U ^ 2) = (q11EdgeS002G008082F02U * q11EdgeS002G008082F02U) := pow_two q11EdgeS002G008082F02U
  have hBridge8 : (q11EdgeS002G008082F02U ^ 2) = N3.frac (604486165602189888884440083608923286225368201) (25231619049680380424685904096213230025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
  have hInt10 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1009264761987215216987436163848529201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (155681282970000000 : Int) * (155681282970000000 : Int) * (1009264761987215216987436163848529201 : Int) = (24236661867185212020900000000000000 : Int) * 1004621700933846649 * 1004621700933846649 := rfl
  have hBridge14 : (q11EdgeS002G008082Y * q11EdgeS002G008082Y) = N3.frac (24236661867185212020900000000000000) (1009264761987215216987436163848529201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G008082Y ^ 2) = (q11EdgeS002G008082Y * q11EdgeS002G008082Y) := pow_two q11EdgeS002G008082Y
  have hBridge16 : (q11EdgeS002G008082Y ^ 2) = N3.frac (24236661867185212020900000000000000) (1009264761987215216987436163848529201) := hBridge15.trans hBridge14
  have hInt17 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1009264761987215216987436163848529201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((604486165602189888884440083608923286225368201 : Int) * 1009264761987215216987436163848529201 + (24236661867185212020900000000000000 : Int) * 25231619049680380424685904096213230025000000) * (25231619049680380424685904096213230025000000 : Int) = (605092082148869519184962583608923286225368201 : Int) * 25231619049680380424685904096213230025000000 * 1009264761987215216987436163848529201 := rfl
  have hBridge21 : ((q11EdgeS002G008082F02U ^ 2) + (q11EdgeS002G008082Y ^ 2)) = N3.frac (605092082148869519184962583608923286225368201) (25231619049680380424685904096213230025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G008082F02LogArgument = N3.frac (605092082148869519184962583608923286225368201) (25231619049680380424685904096213230025000000) := rfl
  have hInt23 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (605092082148869519184962583608923286225368201 : Int) * 25231619049680380424685904096213230025000000 = (605092082148869519184962583608923286225368201 : Int) * 25231619049680380424685904096213230025000000 := rfl
  have hBridge26 : ((q11EdgeS002G008082F02U ^ 2) + (q11EdgeS002G008082Y ^ 2)) = q11EdgeS002G008082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G008082F02AtanArgument_exact : q11EdgeS002G008082F02U / q11EdgeS002G008082Y = q11EdgeS002G008082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G008082F02U = N3.frac (24586300364271764279101) (5023108504669233245000) := rfl
  have hBridge2 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (155681282970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24586300364271764279101 : Int) * 1004621700933846649 * (778406414850000000000 : Int) = (24586300364271764279101 : Int) * 5023108504669233245000 * (155681282970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G008082F02U / q11EdgeS002G008082Y) = N3.frac (24586300364271764279101) (778406414850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G008082F02AtanArgument = N3.frac (24586300364271764279101) (778406414850000000000) := rfl
  have hInt10 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24586300364271764279101 : Int) * 778406414850000000000 = (24586300364271764279101 : Int) * 778406414850000000000 := rfl
  have hBridge13 : (q11EdgeS002G008082F02U / q11EdgeS002G008082Y) = q11EdgeS002G008082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G008082F02LogK : Int := 5
def q11EdgeS002G008082F02LogDown : Rat := ((823998079165 : Rat) / 1099511627776)
def q11EdgeS002G008082F02LogUp : Rat := ((411999039583 : Rat) / 549755813888)
def q11EdgeS002G008082F02LogY : Rat := ((-275513548611 : Rat) / 1923509706941)
theorem q11EdgeS002G008082F02LogK_exact : logRed q11EdgeS002G008082F02LogArgument = q11EdgeS002G008082F02LogK := by
  have hBridge1 : q11EdgeS002G008082F02LogArgument = N3.frac (605092082148869519184962583608923286225368201) (25231619049680380424685904096213230025000000) := rfl
  have hInt2 : (25231619049680380424685904096213230025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9385633103493237881711616738617025802871801 : Int) * 605092082148869519184962583608923286225368201 + (-225081563957348188641613885266071928316646977 : Int) * 25231619049680380424685904096213230025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G008082F02LogArgument.num = (605092082148869519184962583608923286225368201 : Int) ∧ q11EdgeS002G008082F02LogArgument.den = (25231619049680380424685904096213230025000000 : Nat) := N3.canonical hInt2 (9385633103493237881711616738617025802871801) (-225081563957348188641613885266071928316646977) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 605092082148869519184962583608923286225368201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (605092082148869519184962583608923286225368201 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 605092082148869519184962583608923286225368201 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25231619049680380424685904096213230025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25231619049680380424685904096213230025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25231619049680380424685904096213230025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (403705904794886086794974465539411680400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (605092082148869519184962583608923286225368201 : Int) * 1 * (403705904794886086794974465539411680400000000 : Int) = (605092082148869519184962583608923286225368201 : Int) * 25231619049680380424685904096213230025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G008082F02LogArgument / pow2z (4 : Int)) = N3.frac (605092082148869519184962583608923286225368201) (403705904794886086794974465539411680400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (403705904794886086794974465539411680400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 403705904794886086794974465539411680399999999 rfl
  have hInt41 : (4 : Int) * 403705904794886086794974465539411680400000000 < (605092082148869519184962583608923286225368201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200452627267064210374989888669123137076104602 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G008082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G008082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G008082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 605092082148869519184962583608923286225368201 : Int) - (Nat.log2 25231619049680380424685904096213230025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G008082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G008082F02LogDown_exact : rdn (q11EdgeS002G008082F02LogArgument / pow2z q11EdgeS002G008082F02LogK) = q11EdgeS002G008082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G008082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G008082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G008082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F02LogArgument = N3.frac (605092082148869519184962583608923286225368201) (25231619049680380424685904096213230025000000) := rfl
  have hInt10 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (807411809589772173589948931078823360800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (605092082148869519184962583608923286225368201 : Int) * 1 * (807411809589772173589948931078823360800000000 : Int) = (605092082148869519184962583608923286225368201 : Int) * 25231619049680380424685904096213230025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F02LogArgument / pow2z q11EdgeS002G008082F02LogK) = N3.frac (605092082148869519184962583608923286225368201) (807411809589772173589948931078823360800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (807411809589772173589948931078823360800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (823998079165 : Int) * 807411809589772173589948931078823360800000000 ≤ (605092082148869519184962583608923286225368201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 763639329203809566106318528835991734458750976 rfl
  have hInt18 : (605092082148869519184962583608923286225368201 : Int) * 1099511627776 < ((823998079165 : Int)+1) * 807411809589772173589948931078823360800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43772480385962607483630402242831626341249023 rfl
  have hBridge19 : (rdn (q11EdgeS002G008082F02LogArgument / pow2z q11EdgeS002G008082F02LogK)) = N3.frac (823998079165) 1099511627776 := root129_rdn_cert (823998079165 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G008082F02LogDown = N3.frac (823998079165) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (823998079165 : Int) * 1099511627776 = (823998079165 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G008082F02LogArgument / pow2z q11EdgeS002G008082F02LogK)) = q11EdgeS002G008082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G008082F02LogUp_exact : rup (q11EdgeS002G008082F02LogArgument / pow2z q11EdgeS002G008082F02LogK) = q11EdgeS002G008082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G008082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G008082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G008082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F02LogArgument = N3.frac (605092082148869519184962583608923286225368201) (25231619049680380424685904096213230025000000) := rfl
  have hInt10 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (807411809589772173589948931078823360800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (605092082148869519184962583608923286225368201 : Int) * 1 * (807411809589772173589948931078823360800000000 : Int) = (605092082148869519184962583608923286225368201 : Int) * 25231619049680380424685904096213230025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F02LogArgument / pow2z q11EdgeS002G008082F02LogK) = N3.frac (605092082148869519184962583608923286225368201) (807411809589772173589948931078823360800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (807411809589772173589948931078823360800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((823998079166 : Int)-1) * 807411809589772173589948931078823360800000000 < (605092082148869519184962583608923286225368201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 763639329203809566106318528835991734458750975 rfl
  have hInt18 : (605092082148869519184962583608923286225368201 : Int) * 1099511627776 ≤ (823998079166 : Int) * 807411809589772173589948931078823360800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43772480385962607483630402242831626341249024 rfl
  have hBridge19 : (rup (q11EdgeS002G008082F02LogArgument / pow2z q11EdgeS002G008082F02LogK)) = N3.frac (823998079166) 1099511627776 := root129_rup_cert (823998079166 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G008082F02LogUp = N3.frac (411999039583) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (823998079166 : Int) * 549755813888 = (411999039583 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G008082F02LogArgument / pow2z q11EdgeS002G008082F02LogK)) = q11EdgeS002G008082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G008082F02LogY_exact : logCoordinate q11EdgeS002G008082F02LogDown = q11EdgeS002G008082F02LogY := by
  have hBridge1 : q11EdgeS002G008082F02LogDown = N3.frac (823998079165) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((823998079165 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-275513548611 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G008082F02LogDown - (1 : Rat)) = N3.frac (-275513548611) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((823998079165 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1923509706941 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G008082F02LogDown + (1 : Rat)) = N3.frac (1923509706941) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-275513548611 : Int) * 1099511627776 * (1923509706941 : Int) = (-275513548611 : Int) * 1099511627776 * (1923509706941 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G008082F02LogDown - (1 : Rat)) / (q11EdgeS002G008082F02LogDown + (1 : Rat))) = N3.frac (-275513548611) (1923509706941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G008082F02LogDown = ((q11EdgeS002G008082F02LogDown - (1 : Rat)) / (q11EdgeS002G008082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G008082F02LogDown = N3.frac (-275513548611) (1923509706941) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G008082F02LogY = N3.frac (-275513548611) (1923509706941) := rfl
  have hInt23 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-275513548611 : Int) * 1923509706941 = (-275513548611 : Int) * 1923509706941 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G008082F02LogDown = q11EdgeS002G008082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G008082F02LogH0 : Rat := ((38397529241582577975943350504858639712915942732844393718647131441034851179441508679036148350377787638423351226636233279330996 : Rat) / 38133486360359567547021224691402948785051685875684032327478066255855173498238098073342693074270071326453640996793219730127055)
def q11EdgeS002G008082F02LogH1 : Rat := ((10435416726519818377187006878373226127318562261584339633121819095945259190901418410308281222801932663 : Rat) / 30919965640842458925209445280816065071412185918306614120272489275369796273612631690262719905581152965)
def q11EdgeS002G008082F02LogH2 : Rat := ((565430062506024454419175065078723282252679511173963978713875902631473805216 : Rat) / 2785665613903710385580648238771367496130421937297444392616179997922124660255)
def q11EdgeS002G008082F02LogH3 : Rat := ((153024176050424542324522977582041930304759293591911 : Rat) / 1054067090856936720213030047566133732092500313512797)
def q11EdgeS002G008082F02LogH4 : Rat := ((41381954958872801479616180 : Rat) / 366289069676928918654170619)
def q11EdgeS002G008082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G008082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G008082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G008082F02LogP1 : Rat := ((75907715468225860029321 : Rat) / 3699889592696251703577481)
def q11EdgeS002G008082F02LogP2 : Rat := ((5761981267605135496706636223227300882979721041 : Rat) / 13689182998142035327441948669690048468733770305361)
def q11EdgeS002G008082F02LogP3 : Rat := ((437378834594617992317642542150856426871163227672918251172168660643161 : Rat) / 50648465707340188828739058886752136293280398859953534411203272689493175641)
def q11EdgeS002G008082F02LogP4 : Rat := ((33200428128232484081406945195013063280771197191358764598092718487415097124426369642178123681 : Rat) / 187393731156620963183087547156461000432801126777615843153166601668907856203712919334925575185340321)
def q11EdgeS002G008082F02LogP5 : Rat := ((2520168651781153869076790086984652618452537322546954862473146013845284089506786032120670986784148733000895424450601 : Rat) / 693336115642901228127658630752780887000939743194255133226873931924639518149783601333503510441274024117338927214422176911401)
def q11EdgeS002G008082F02LogP6 : Rat := ((191300244951346204664193462217338877448563285323425480275767940469423661521170768717786179387697198354109933504752918170481935482176071921 : Rat) / 2565267078507615094301705168593437196055965348369578919824256715589354790614104160880765954267713163034587545031583829271014753900633959510875760881)
theorem q11EdgeS002G008082F02LogH6_exact : hsum (q11EdgeS002G008082F02LogY ^ 2) 6 0 = q11EdgeS002G008082F02LogH6 := by
  have hBridge1 : q11EdgeS002G008082F02LogY = N3.frac (-275513548611) (1923509706941) := rfl
  have hInt2 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275513548611 : Int) * (-275513548611 : Int) * (3699889592696251703577481 : Int) = (75907715468225860029321 : Int) * 1923509706941 * 1923509706941 := rfl
  have hBridge6 : (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogY) = N3.frac (75907715468225860029321) (3699889592696251703577481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F02LogY ^ 2) = (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogY) := pow_two q11EdgeS002G008082F02LogY
  have hBridge8 : (q11EdgeS002G008082F02LogY ^ 2) = N3.frac (75907715468225860029321) (3699889592696251703577481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G008082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G008082F02LogH5_exact : hsum (q11EdgeS002G008082F02LogY ^ 2) 5 1 = q11EdgeS002G008082F02LogH5 := by
  have hBridge1 : q11EdgeS002G008082F02LogY = N3.frac (-275513548611) (1923509706941) := rfl
  have hInt2 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275513548611 : Int) * (-275513548611 : Int) * (3699889592696251703577481 : Int) = (75907715468225860029321 : Int) * 1923509706941 * 1923509706941 := rfl
  have hBridge6 : (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogY) = N3.frac (75907715468225860029321) (3699889592696251703577481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F02LogY ^ 2) = (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogY) := pow_two q11EdgeS002G008082F02LogY
  have hBridge8 : (q11EdgeS002G008082F02LogY ^ 2) = N3.frac (75907715468225860029321) (3699889592696251703577481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75907715468225860029321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3699889592696251703577481 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G008082F02LogY ^ 2) * q11EdgeS002G008082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G008082F02LogY ^ 2) * q11EdgeS002G008082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G008082F02LogY ^ 2) * q11EdgeS002G008082F02LogH6)) = q11EdgeS002G008082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082F02LogY ^ 2) 5 0 q11EdgeS002G008082F02LogH6 q11EdgeS002G008082F02LogH5 q11EdgeS002G008082F02LogH6_exact hBridge32
theorem q11EdgeS002G008082F02LogH4_exact : hsum (q11EdgeS002G008082F02LogY ^ 2) 4 2 = q11EdgeS002G008082F02LogH4 := by
  have hBridge1 : q11EdgeS002G008082F02LogY = N3.frac (-275513548611) (1923509706941) := rfl
  have hInt2 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275513548611 : Int) * (-275513548611 : Int) * (3699889592696251703577481 : Int) = (75907715468225860029321 : Int) * 1923509706941 * 1923509706941 := rfl
  have hBridge6 : (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogY) = N3.frac (75907715468225860029321) (3699889592696251703577481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F02LogY ^ 2) = (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogY) := pow_two q11EdgeS002G008082F02LogY
  have hBridge8 : (q11EdgeS002G008082F02LogY ^ 2) = N3.frac (75907715468225860029321) (3699889592696251703577481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F02LogH4 = N3.frac (41381954958872801479616180) (366289069676928918654170619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40698785519658768739352291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75907715468225860029321 : Int) * (1 : Int) * (40698785519658768739352291 : Int) = (75907715468225860029321 : Int) * 3699889592696251703577481 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G008082F02LogY ^ 2) * q11EdgeS002G008082F02LogH5) = N3.frac (75907715468225860029321) (40698785519658768739352291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40698785519658768739352291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (366289069676928918654170619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40698785519658768739352291 + (75907715468225860029321 : Int) * 9) * (366289069676928918654170619 : Int) = (41381954958872801479616180 : Int) * 9 * 40698785519658768739352291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G008082F02LogY ^ 2) * q11EdgeS002G008082F02LogH5)) = N3.frac (41381954958872801479616180) (366289069676928918654170619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (366289069676928918654170619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (366289069676928918654170619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41381954958872801479616180 : Int) * 366289069676928918654170619 = (41381954958872801479616180 : Int) * 366289069676928918654170619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G008082F02LogY ^ 2) * q11EdgeS002G008082F02LogH5)) = q11EdgeS002G008082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082F02LogY ^ 2) 4 1 q11EdgeS002G008082F02LogH5 q11EdgeS002G008082F02LogH4 q11EdgeS002G008082F02LogH5_exact hBridge32
theorem q11EdgeS002G008082F02LogH3_exact : hsum (q11EdgeS002G008082F02LogY ^ 2) 3 3 = q11EdgeS002G008082F02LogH3 := by
  have hBridge1 : q11EdgeS002G008082F02LogY = N3.frac (-275513548611) (1923509706941) := rfl
  have hInt2 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275513548611 : Int) * (-275513548611 : Int) * (3699889592696251703577481 : Int) = (75907715468225860029321 : Int) * 1923509706941 * 1923509706941 := rfl
  have hBridge6 : (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogY) = N3.frac (75907715468225860029321) (3699889592696251703577481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F02LogY ^ 2) = (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogY) := pow_two q11EdgeS002G008082F02LogY
  have hBridge8 : (q11EdgeS002G008082F02LogY ^ 2) = N3.frac (75907715468225860029321) (3699889592696251703577481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F02LogH3 = N3.frac (153024176050424542324522977582041930304759293591911) (1054067090856936720213030047566133732092500313512797) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082F02LogH4 = N3.frac (41381954958872801479616180) (366289069676928918654170619) := rfl
  have hInt19 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (366289069676928918654170619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (150581012979562388601861435366590533156071473358971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75907715468225860029321 : Int) * (41381954958872801479616180 : Int) * (150581012979562388601861435366590533156071473358971 : Int) = (349023295837450531808791745064485306955402890420 : Int) * 3699889592696251703577481 * 366289069676928918654170619 := rfl
  have hBridge23 : ((q11EdgeS002G008082F02LogY ^ 2) * q11EdgeS002G008082F02LogH4) = N3.frac (349023295837450531808791745064485306955402890420) (150581012979562388601861435366590533156071473358971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (150581012979562388601861435366590533156071473358971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1054067090856936720213030047566133732092500313512797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 150581012979562388601861435366590533156071473358971 + (349023295837450531808791745064485306955402890420 : Int) * 7) * (1054067090856936720213030047566133732092500313512797 : Int) = (153024176050424542324522977582041930304759293591911 : Int) * 7 * 150581012979562388601861435366590533156071473358971 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G008082F02LogY ^ 2) * q11EdgeS002G008082F02LogH4)) = N3.frac (153024176050424542324522977582041930304759293591911) (1054067090856936720213030047566133732092500313512797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1054067090856936720213030047566133732092500313512797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1054067090856936720213030047566133732092500313512797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (153024176050424542324522977582041930304759293591911 : Int) * 1054067090856936720213030047566133732092500313512797 = (153024176050424542324522977582041930304759293591911 : Int) * 1054067090856936720213030047566133732092500313512797 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G008082F02LogY ^ 2) * q11EdgeS002G008082F02LogH4)) = q11EdgeS002G008082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082F02LogY ^ 2) 3 2 q11EdgeS002G008082F02LogH4 q11EdgeS002G008082F02LogH3 q11EdgeS002G008082F02LogH4_exact hBridge32
theorem q11EdgeS002G008082F02LogH2_exact : hsum (q11EdgeS002G008082F02LogY ^ 2) 2 4 = q11EdgeS002G008082F02LogH2 := by
  have hBridge1 : q11EdgeS002G008082F02LogY = N3.frac (-275513548611) (1923509706941) := rfl
  have hInt2 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275513548611 : Int) * (-275513548611 : Int) * (3699889592696251703577481 : Int) = (75907715468225860029321 : Int) * 1923509706941 * 1923509706941 := rfl
  have hBridge6 : (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogY) = N3.frac (75907715468225860029321) (3699889592696251703577481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F02LogY ^ 2) = (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogY) := pow_two q11EdgeS002G008082F02LogY
  have hBridge8 : (q11EdgeS002G008082F02LogY ^ 2) = N3.frac (75907715468225860029321) (3699889592696251703577481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F02LogH2 = N3.frac (565430062506024454419175065078723282252679511173963978713875902631473805216) (2785665613903710385580648238771367496130421937297444392616179997922124660255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082F02LogH3 = N3.frac (153024176050424542324522977582041930304759293591911) (1054067090856936720213030047566133732092500313512797) := rfl
  have hInt19 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1054067090856936720213030047566133732092500313512797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (557133122780742077116129647754273499226084387459488878523235999584424932051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75907715468225860029321 : Int) * (153024176050424542324522977582041930304759293591911 : Int) * (557133122780742077116129647754273499226084387459488878523235999584424932051 : Int) = (1659387945056475460609083464889956605319024742895020038127980609409774633 : Int) * 3699889592696251703577481 * 1054067090856936720213030047566133732092500313512797 := rfl
  have hBridge23 : ((q11EdgeS002G008082F02LogY ^ 2) * q11EdgeS002G008082F02LogH3) = N3.frac (1659387945056475460609083464889956605319024742895020038127980609409774633) (557133122780742077116129647754273499226084387459488878523235999584424932051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (557133122780742077116129647754273499226084387459488878523235999584424932051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2785665613903710385580648238771367496130421937297444392616179997922124660255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 557133122780742077116129647754273499226084387459488878523235999584424932051 + (1659387945056475460609083464889956605319024742895020038127980609409774633 : Int) * 5) * (2785665613903710385580648238771367496130421937297444392616179997922124660255 : Int) = (565430062506024454419175065078723282252679511173963978713875902631473805216 : Int) * 5 * 557133122780742077116129647754273499226084387459488878523235999584424932051 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G008082F02LogY ^ 2) * q11EdgeS002G008082F02LogH3)) = N3.frac (565430062506024454419175065078723282252679511173963978713875902631473805216) (2785665613903710385580648238771367496130421937297444392616179997922124660255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2785665613903710385580648238771367496130421937297444392616179997922124660255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2785665613903710385580648238771367496130421937297444392616179997922124660255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (565430062506024454419175065078723282252679511173963978713875902631473805216 : Int) * 2785665613903710385580648238771367496130421937297444392616179997922124660255 = (565430062506024454419175065078723282252679511173963978713875902631473805216 : Int) * 2785665613903710385580648238771367496130421937297444392616179997922124660255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G008082F02LogY ^ 2) * q11EdgeS002G008082F02LogH3)) = q11EdgeS002G008082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082F02LogY ^ 2) 2 3 q11EdgeS002G008082F02LogH3 q11EdgeS002G008082F02LogH2 q11EdgeS002G008082F02LogH3_exact hBridge32
theorem q11EdgeS002G008082F02LogH1_exact : hsum (q11EdgeS002G008082F02LogY ^ 2) 1 5 = q11EdgeS002G008082F02LogH1 := by
  have hBridge1 : q11EdgeS002G008082F02LogY = N3.frac (-275513548611) (1923509706941) := rfl
  have hInt2 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275513548611 : Int) * (-275513548611 : Int) * (3699889592696251703577481 : Int) = (75907715468225860029321 : Int) * 1923509706941 * 1923509706941 := rfl
  have hBridge6 : (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogY) = N3.frac (75907715468225860029321) (3699889592696251703577481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F02LogY ^ 2) = (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogY) := pow_two q11EdgeS002G008082F02LogY
  have hBridge8 : (q11EdgeS002G008082F02LogY ^ 2) = N3.frac (75907715468225860029321) (3699889592696251703577481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F02LogH1 = N3.frac (10435416726519818377187006878373226127318562261584339633121819095945259190901418410308281222801932663) (30919965640842458925209445280816065071412185918306614120272489275369796273612631690262719905581152965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082F02LogH2 = N3.frac (565430062506024454419175065078723282252679511173963978713875902631473805216) (2785665613903710385580648238771367496130421937297444392616179997922124660255) := rfl
  have hInt19 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2785665613903710385580648238771367496130421937297444392616179997922124660255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10306655213614152975069815093605355023804061972768871373424163091789932091204210563420906635193717655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75907715468225860029321 : Int) * (565430062506024454419175065078723282252679511173963978713875902631473805216 : Int) * (10306655213614152975069815093605355023804061972768871373424163091789932091204210563420906635193717655 : Int) = (42920504301888467372397261589290367838166762938489419899218668051775699899069282295791529202738336 : Int) * 3699889592696251703577481 * 2785665613903710385580648238771367496130421937297444392616179997922124660255 := rfl
  have hBridge23 : ((q11EdgeS002G008082F02LogY ^ 2) * q11EdgeS002G008082F02LogH2) = N3.frac (42920504301888467372397261589290367838166762938489419899218668051775699899069282295791529202738336) (10306655213614152975069815093605355023804061972768871373424163091789932091204210563420906635193717655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10306655213614152975069815093605355023804061972768871373424163091789932091204210563420906635193717655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30919965640842458925209445280816065071412185918306614120272489275369796273612631690262719905581152965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10306655213614152975069815093605355023804061972768871373424163091789932091204210563420906635193717655 + (42920504301888467372397261589290367838166762938489419899218668051775699899069282295791529202738336 : Int) * 3) * (30919965640842458925209445280816065071412185918306614120272489275369796273612631690262719905581152965 : Int) = (10435416726519818377187006878373226127318562261584339633121819095945259190901418410308281222801932663 : Int) * 3 * 10306655213614152975069815093605355023804061972768871373424163091789932091204210563420906635193717655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G008082F02LogY ^ 2) * q11EdgeS002G008082F02LogH2)) = N3.frac (10435416726519818377187006878373226127318562261584339633121819095945259190901418410308281222801932663) (30919965640842458925209445280816065071412185918306614120272489275369796273612631690262719905581152965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30919965640842458925209445280816065071412185918306614120272489275369796273612631690262719905581152965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30919965640842458925209445280816065071412185918306614120272489275369796273612631690262719905581152965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10435416726519818377187006878373226127318562261584339633121819095945259190901418410308281222801932663 : Int) * 30919965640842458925209445280816065071412185918306614120272489275369796273612631690262719905581152965 = (10435416726519818377187006878373226127318562261584339633121819095945259190901418410308281222801932663 : Int) * 30919965640842458925209445280816065071412185918306614120272489275369796273612631690262719905581152965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G008082F02LogY ^ 2) * q11EdgeS002G008082F02LogH2)) = q11EdgeS002G008082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082F02LogY ^ 2) 1 4 q11EdgeS002G008082F02LogH2 q11EdgeS002G008082F02LogH1 q11EdgeS002G008082F02LogH2_exact hBridge32
theorem q11EdgeS002G008082F02LogH0_exact : hsum (q11EdgeS002G008082F02LogY ^ 2) 0 6 = q11EdgeS002G008082F02LogH0 := by
  have hBridge1 : q11EdgeS002G008082F02LogY = N3.frac (-275513548611) (1923509706941) := rfl
  have hInt2 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275513548611 : Int) * (-275513548611 : Int) * (3699889592696251703577481 : Int) = (75907715468225860029321 : Int) * 1923509706941 * 1923509706941 := rfl
  have hBridge6 : (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogY) = N3.frac (75907715468225860029321) (3699889592696251703577481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F02LogY ^ 2) = (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogY) := pow_two q11EdgeS002G008082F02LogY
  have hBridge8 : (q11EdgeS002G008082F02LogY ^ 2) = N3.frac (75907715468225860029321) (3699889592696251703577481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F02LogH0 = N3.frac (38397529241582577975943350504858639712915942732844393718647131441034851179441508679036148350377787638423351226636233279330996) (38133486360359567547021224691402948785051685875684032327478066255855173498238098073342693074270071326453640996793219730127055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082F02LogH1 = N3.frac (10435416726519818377187006878373226127318562261584339633121819095945259190901418410308281222801932663) (30919965640842458925209445280816065071412185918306614120272489275369796273612631690262719905581152965) := rfl
  have hInt19 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30919965640842458925209445280816065071412185918306614120272489275369796273612631690262719905581152965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38133486360359567547021224691402948785051685875684032327478066255855173498238098073342693074270071326453640996793219730127055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75907715468225860029321 : Int) * (10435416726519818377187006878373226127318562261584339633121819095945259190901418410308281222801932663 : Int) * (38133486360359567547021224691402948785051685875684032327478066255855173498238098073342693074270071326453640996793219730127055 : Int) = (264042881223010428922125813455690927864256857160361391169065185179677681203410605693455276107716311969710229843013549203941 : Int) * 3699889592696251703577481 * 30919965640842458925209445280816065071412185918306614120272489275369796273612631690262719905581152965 := rfl
  have hBridge23 : ((q11EdgeS002G008082F02LogY ^ 2) * q11EdgeS002G008082F02LogH1) = N3.frac (264042881223010428922125813455690927864256857160361391169065185179677681203410605693455276107716311969710229843013549203941) (38133486360359567547021224691402948785051685875684032327478066255855173498238098073342693074270071326453640996793219730127055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38133486360359567547021224691402948785051685875684032327478066255855173498238098073342693074270071326453640996793219730127055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38133486360359567547021224691402948785051685875684032327478066255855173498238098073342693074270071326453640996793219730127055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38133486360359567547021224691402948785051685875684032327478066255855173498238098073342693074270071326453640996793219730127055 + (264042881223010428922125813455690927864256857160361391169065185179677681203410605693455276107716311969710229843013549203941 : Int) * 1) * (38133486360359567547021224691402948785051685875684032327478066255855173498238098073342693074270071326453640996793219730127055 : Int) = (38397529241582577975943350504858639712915942732844393718647131441034851179441508679036148350377787638423351226636233279330996 : Int) * 1 * 38133486360359567547021224691402948785051685875684032327478066255855173498238098073342693074270071326453640996793219730127055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G008082F02LogY ^ 2) * q11EdgeS002G008082F02LogH1)) = N3.frac (38397529241582577975943350504858639712915942732844393718647131441034851179441508679036148350377787638423351226636233279330996) (38133486360359567547021224691402948785051685875684032327478066255855173498238098073342693074270071326453640996793219730127055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38133486360359567547021224691402948785051685875684032327478066255855173498238098073342693074270071326453640996793219730127055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38133486360359567547021224691402948785051685875684032327478066255855173498238098073342693074270071326453640996793219730127055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38397529241582577975943350504858639712915942732844393718647131441034851179441508679036148350377787638423351226636233279330996 : Int) * 38133486360359567547021224691402948785051685875684032327478066255855173498238098073342693074270071326453640996793219730127055 = (38397529241582577975943350504858639712915942732844393718647131441034851179441508679036148350377787638423351226636233279330996 : Int) * 38133486360359567547021224691402948785051685875684032327478066255855173498238098073342693074270071326453640996793219730127055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G008082F02LogY ^ 2) * q11EdgeS002G008082F02LogH1)) = q11EdgeS002G008082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082F02LogY ^ 2) 0 5 q11EdgeS002G008082F02LogH1 q11EdgeS002G008082F02LogH0 q11EdgeS002G008082F02LogH1_exact hBridge32
theorem q11EdgeS002G008082F02LogP0_exact : (q11EdgeS002G008082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G008082F02LogP0 := by
  have hBridge1 : q11EdgeS002G008082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G008082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G008082F02LogP1_exact : (q11EdgeS002G008082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G008082F02LogP1 := by
  have hBridge1 : q11EdgeS002G008082F02LogP1 = N3.frac (75907715468225860029321) (3699889592696251703577481) := rfl
  have hBridge2 : q11EdgeS002G008082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G008082F02LogY = N3.frac (-275513548611) (1923509706941) := rfl
  have hInt4 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275513548611 : Int) * (-275513548611 : Int) * (3699889592696251703577481 : Int) = (75907715468225860029321 : Int) * 1923509706941 * 1923509706941 := rfl
  have hBridge8 : (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogY) = N3.frac (75907715468225860029321) (3699889592696251703577481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F02LogY ^ 2) = (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogY) := pow_two q11EdgeS002G008082F02LogY
  have hBridge10 : (q11EdgeS002G008082F02LogY ^ 2) = N3.frac (75907715468225860029321) (3699889592696251703577481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (75907715468225860029321 : Int) * (3699889592696251703577481 : Int) = (75907715468225860029321 : Int) * 1 * 3699889592696251703577481 := rfl
  have hBridge15 : (q11EdgeS002G008082F02LogP0 * (q11EdgeS002G008082F02LogY ^ 2)) = N3.frac (75907715468225860029321) (3699889592696251703577481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75907715468225860029321 : Int) * 3699889592696251703577481 = (75907715468225860029321 : Int) * 3699889592696251703577481 := rfl
  have hBridge19 : (q11EdgeS002G008082F02LogP0 * (q11EdgeS002G008082F02LogY ^ 2)) = q11EdgeS002G008082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F02LogY ^ 2) 0 q11EdgeS002G008082F02LogP0 q11EdgeS002G008082F02LogP1 q11EdgeS002G008082F02LogP0_exact hBridge19
theorem q11EdgeS002G008082F02LogP2_exact : (q11EdgeS002G008082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G008082F02LogP2 := by
  have hBridge1 : q11EdgeS002G008082F02LogP2 = N3.frac (5761981267605135496706636223227300882979721041) (13689182998142035327441948669690048468733770305361) := rfl
  have hBridge2 : q11EdgeS002G008082F02LogP1 = N3.frac (75907715468225860029321) (3699889592696251703577481) := rfl
  have hBridge3 : q11EdgeS002G008082F02LogY = N3.frac (-275513548611) (1923509706941) := rfl
  have hInt4 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275513548611 : Int) * (-275513548611 : Int) * (3699889592696251703577481 : Int) = (75907715468225860029321 : Int) * 1923509706941 * 1923509706941 := rfl
  have hBridge8 : (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogY) = N3.frac (75907715468225860029321) (3699889592696251703577481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F02LogY ^ 2) = (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogY) := pow_two q11EdgeS002G008082F02LogY
  have hBridge10 : (q11EdgeS002G008082F02LogY ^ 2) = N3.frac (75907715468225860029321) (3699889592696251703577481) := hBridge9.trans hBridge8
  have hInt11 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13689182998142035327441948669690048468733770305361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75907715468225860029321 : Int) * (75907715468225860029321 : Int) * (13689182998142035327441948669690048468733770305361 : Int) = (5761981267605135496706636223227300882979721041 : Int) * 3699889592696251703577481 * 3699889592696251703577481 := rfl
  have hBridge15 : (q11EdgeS002G008082F02LogP1 * (q11EdgeS002G008082F02LogY ^ 2)) = N3.frac (5761981267605135496706636223227300882979721041) (13689182998142035327441948669690048468733770305361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13689182998142035327441948669690048468733770305361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13689182998142035327441948669690048468733770305361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5761981267605135496706636223227300882979721041 : Int) * 13689182998142035327441948669690048468733770305361 = (5761981267605135496706636223227300882979721041 : Int) * 13689182998142035327441948669690048468733770305361 := rfl
  have hBridge19 : (q11EdgeS002G008082F02LogP1 * (q11EdgeS002G008082F02LogY ^ 2)) = q11EdgeS002G008082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F02LogY ^ 2) 1 q11EdgeS002G008082F02LogP1 q11EdgeS002G008082F02LogP2 q11EdgeS002G008082F02LogP1_exact hBridge19
theorem q11EdgeS002G008082F02LogP3_exact : (q11EdgeS002G008082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G008082F02LogP3 := by
  have hBridge1 : q11EdgeS002G008082F02LogP3 = N3.frac (437378834594617992317642542150856426871163227672918251172168660643161) (50648465707340188828739058886752136293280398859953534411203272689493175641) := rfl
  have hBridge2 : q11EdgeS002G008082F02LogP2 = N3.frac (5761981267605135496706636223227300882979721041) (13689182998142035327441948669690048468733770305361) := rfl
  have hBridge3 : q11EdgeS002G008082F02LogY = N3.frac (-275513548611) (1923509706941) := rfl
  have hInt4 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275513548611 : Int) * (-275513548611 : Int) * (3699889592696251703577481 : Int) = (75907715468225860029321 : Int) * 1923509706941 * 1923509706941 := rfl
  have hBridge8 : (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogY) = N3.frac (75907715468225860029321) (3699889592696251703577481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F02LogY ^ 2) = (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogY) := pow_two q11EdgeS002G008082F02LogY
  have hBridge10 : (q11EdgeS002G008082F02LogY ^ 2) = N3.frac (75907715468225860029321) (3699889592696251703577481) := hBridge9.trans hBridge8
  have hInt11 : (13689182998142035327441948669690048468733770305361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50648465707340188828739058886752136293280398859953534411203272689493175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5761981267605135496706636223227300882979721041 : Int) * (75907715468225860029321 : Int) * (50648465707340188828739058886752136293280398859953534411203272689493175641 : Int) = (437378834594617992317642542150856426871163227672918251172168660643161 : Int) * 13689182998142035327441948669690048468733770305361 * 3699889592696251703577481 := rfl
  have hBridge15 : (q11EdgeS002G008082F02LogP2 * (q11EdgeS002G008082F02LogY ^ 2)) = N3.frac (437378834594617992317642542150856426871163227672918251172168660643161) (50648465707340188828739058886752136293280398859953534411203272689493175641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50648465707340188828739058886752136293280398859953534411203272689493175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50648465707340188828739058886752136293280398859953534411203272689493175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (437378834594617992317642542150856426871163227672918251172168660643161 : Int) * 50648465707340188828739058886752136293280398859953534411203272689493175641 = (437378834594617992317642542150856426871163227672918251172168660643161 : Int) * 50648465707340188828739058886752136293280398859953534411203272689493175641 := rfl
  have hBridge19 : (q11EdgeS002G008082F02LogP2 * (q11EdgeS002G008082F02LogY ^ 2)) = q11EdgeS002G008082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F02LogY ^ 2) 2 q11EdgeS002G008082F02LogP2 q11EdgeS002G008082F02LogP3 q11EdgeS002G008082F02LogP2_exact hBridge19
theorem q11EdgeS002G008082F02LogP4_exact : (q11EdgeS002G008082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G008082F02LogP4 := by
  have hBridge1 : q11EdgeS002G008082F02LogP4 = N3.frac (33200428128232484081406945195013063280771197191358764598092718487415097124426369642178123681) (187393731156620963183087547156461000432801126777615843153166601668907856203712919334925575185340321) := rfl
  have hBridge2 : q11EdgeS002G008082F02LogP3 = N3.frac (437378834594617992317642542150856426871163227672918251172168660643161) (50648465707340188828739058886752136293280398859953534411203272689493175641) := rfl
  have hBridge3 : q11EdgeS002G008082F02LogY = N3.frac (-275513548611) (1923509706941) := rfl
  have hInt4 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275513548611 : Int) * (-275513548611 : Int) * (3699889592696251703577481 : Int) = (75907715468225860029321 : Int) * 1923509706941 * 1923509706941 := rfl
  have hBridge8 : (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogY) = N3.frac (75907715468225860029321) (3699889592696251703577481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F02LogY ^ 2) = (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogY) := pow_two q11EdgeS002G008082F02LogY
  have hBridge10 : (q11EdgeS002G008082F02LogY ^ 2) = N3.frac (75907715468225860029321) (3699889592696251703577481) := hBridge9.trans hBridge8
  have hInt11 : (50648465707340188828739058886752136293280398859953534411203272689493175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (187393731156620963183087547156461000432801126777615843153166601668907856203712919334925575185340321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (437378834594617992317642542150856426871163227672918251172168660643161 : Int) * (75907715468225860029321 : Int) * (187393731156620963183087547156461000432801126777615843153166601668907856203712919334925575185340321 : Int) = (33200428128232484081406945195013063280771197191358764598092718487415097124426369642178123681 : Int) * 50648465707340188828739058886752136293280398859953534411203272689493175641 * 3699889592696251703577481 := rfl
  have hBridge15 : (q11EdgeS002G008082F02LogP3 * (q11EdgeS002G008082F02LogY ^ 2)) = N3.frac (33200428128232484081406945195013063280771197191358764598092718487415097124426369642178123681) (187393731156620963183087547156461000432801126777615843153166601668907856203712919334925575185340321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (187393731156620963183087547156461000432801126777615843153166601668907856203712919334925575185340321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (187393731156620963183087547156461000432801126777615843153166601668907856203712919334925575185340321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33200428128232484081406945195013063280771197191358764598092718487415097124426369642178123681 : Int) * 187393731156620963183087547156461000432801126777615843153166601668907856203712919334925575185340321 = (33200428128232484081406945195013063280771197191358764598092718487415097124426369642178123681 : Int) * 187393731156620963183087547156461000432801126777615843153166601668907856203712919334925575185340321 := rfl
  have hBridge19 : (q11EdgeS002G008082F02LogP3 * (q11EdgeS002G008082F02LogY ^ 2)) = q11EdgeS002G008082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F02LogY ^ 2) 3 q11EdgeS002G008082F02LogP3 q11EdgeS002G008082F02LogP4 q11EdgeS002G008082F02LogP3_exact hBridge19
theorem q11EdgeS002G008082F02LogP5_exact : (q11EdgeS002G008082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G008082F02LogP5 := by
  have hBridge1 : q11EdgeS002G008082F02LogP5 = N3.frac (2520168651781153869076790086984652618452537322546954862473146013845284089506786032120670986784148733000895424450601) (693336115642901228127658630752780887000939743194255133226873931924639518149783601333503510441274024117338927214422176911401) := rfl
  have hBridge2 : q11EdgeS002G008082F02LogP4 = N3.frac (33200428128232484081406945195013063280771197191358764598092718487415097124426369642178123681) (187393731156620963183087547156461000432801126777615843153166601668907856203712919334925575185340321) := rfl
  have hBridge3 : q11EdgeS002G008082F02LogY = N3.frac (-275513548611) (1923509706941) := rfl
  have hInt4 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275513548611 : Int) * (-275513548611 : Int) * (3699889592696251703577481 : Int) = (75907715468225860029321 : Int) * 1923509706941 * 1923509706941 := rfl
  have hBridge8 : (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogY) = N3.frac (75907715468225860029321) (3699889592696251703577481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F02LogY ^ 2) = (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogY) := pow_two q11EdgeS002G008082F02LogY
  have hBridge10 : (q11EdgeS002G008082F02LogY ^ 2) = N3.frac (75907715468225860029321) (3699889592696251703577481) := hBridge9.trans hBridge8
  have hInt11 : (187393731156620963183087547156461000432801126777615843153166601668907856203712919334925575185340321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (693336115642901228127658630752780887000939743194255133226873931924639518149783601333503510441274024117338927214422176911401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33200428128232484081406945195013063280771197191358764598092718487415097124426369642178123681 : Int) * (75907715468225860029321 : Int) * (693336115642901228127658630752780887000939743194255133226873931924639518149783601333503510441274024117338927214422176911401 : Int) = (2520168651781153869076790086984652618452537322546954862473146013845284089506786032120670986784148733000895424450601 : Int) * 187393731156620963183087547156461000432801126777615843153166601668907856203712919334925575185340321 * 3699889592696251703577481 := rfl
  have hBridge15 : (q11EdgeS002G008082F02LogP4 * (q11EdgeS002G008082F02LogY ^ 2)) = N3.frac (2520168651781153869076790086984652618452537322546954862473146013845284089506786032120670986784148733000895424450601) (693336115642901228127658630752780887000939743194255133226873931924639518149783601333503510441274024117338927214422176911401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (693336115642901228127658630752780887000939743194255133226873931924639518149783601333503510441274024117338927214422176911401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (693336115642901228127658630752780887000939743194255133226873931924639518149783601333503510441274024117338927214422176911401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2520168651781153869076790086984652618452537322546954862473146013845284089506786032120670986784148733000895424450601 : Int) * 693336115642901228127658630752780887000939743194255133226873931924639518149783601333503510441274024117338927214422176911401 = (2520168651781153869076790086984652618452537322546954862473146013845284089506786032120670986784148733000895424450601 : Int) * 693336115642901228127658630752780887000939743194255133226873931924639518149783601333503510441274024117338927214422176911401 := rfl
  have hBridge19 : (q11EdgeS002G008082F02LogP4 * (q11EdgeS002G008082F02LogY ^ 2)) = q11EdgeS002G008082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F02LogY ^ 2) 4 q11EdgeS002G008082F02LogP4 q11EdgeS002G008082F02LogP5 q11EdgeS002G008082F02LogP4_exact hBridge19
theorem q11EdgeS002G008082F02LogP6_exact : (q11EdgeS002G008082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G008082F02LogP6 := by
  have hBridge1 : q11EdgeS002G008082F02LogP6 = N3.frac (191300244951346204664193462217338877448563285323425480275767940469423661521170768717786179387697198354109933504752918170481935482176071921) (2565267078507615094301705168593437196055965348369578919824256715589354790614104160880765954267713163034587545031583829271014753900633959510875760881) := rfl
  have hBridge2 : q11EdgeS002G008082F02LogP5 = N3.frac (2520168651781153869076790086984652618452537322546954862473146013845284089506786032120670986784148733000895424450601) (693336115642901228127658630752780887000939743194255133226873931924639518149783601333503510441274024117338927214422176911401) := rfl
  have hBridge3 : q11EdgeS002G008082F02LogY = N3.frac (-275513548611) (1923509706941) := rfl
  have hInt4 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275513548611 : Int) * (-275513548611 : Int) * (3699889592696251703577481 : Int) = (75907715468225860029321 : Int) * 1923509706941 * 1923509706941 := rfl
  have hBridge8 : (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogY) = N3.frac (75907715468225860029321) (3699889592696251703577481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F02LogY ^ 2) = (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogY) := pow_two q11EdgeS002G008082F02LogY
  have hBridge10 : (q11EdgeS002G008082F02LogY ^ 2) = N3.frac (75907715468225860029321) (3699889592696251703577481) := hBridge9.trans hBridge8
  have hInt11 : (693336115642901228127658630752780887000939743194255133226873931924639518149783601333503510441274024117338927214422176911401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2565267078507615094301705168593437196055965348369578919824256715589354790614104160880765954267713163034587545031583829271014753900633959510875760881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2520168651781153869076790086984652618452537322546954862473146013845284089506786032120670986784148733000895424450601 : Int) * (75907715468225860029321 : Int) * (2565267078507615094301705168593437196055965348369578919824256715589354790614104160880765954267713163034587545031583829271014753900633959510875760881 : Int) = (191300244951346204664193462217338877448563285323425480275767940469423661521170768717786179387697198354109933504752918170481935482176071921 : Int) * 693336115642901228127658630752780887000939743194255133226873931924639518149783601333503510441274024117338927214422176911401 * 3699889592696251703577481 := rfl
  have hBridge15 : (q11EdgeS002G008082F02LogP5 * (q11EdgeS002G008082F02LogY ^ 2)) = N3.frac (191300244951346204664193462217338877448563285323425480275767940469423661521170768717786179387697198354109933504752918170481935482176071921) (2565267078507615094301705168593437196055965348369578919824256715589354790614104160880765954267713163034587545031583829271014753900633959510875760881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2565267078507615094301705168593437196055965348369578919824256715589354790614104160880765954267713163034587545031583829271014753900633959510875760881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2565267078507615094301705168593437196055965348369578919824256715589354790614104160880765954267713163034587545031583829271014753900633959510875760881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (191300244951346204664193462217338877448563285323425480275767940469423661521170768717786179387697198354109933504752918170481935482176071921 : Int) * 2565267078507615094301705168593437196055965348369578919824256715589354790614104160880765954267713163034587545031583829271014753900633959510875760881 = (191300244951346204664193462217338877448563285323425480275767940469423661521170768717786179387697198354109933504752918170481935482176071921 : Int) * 2565267078507615094301705168593437196055965348369578919824256715589354790614104160880765954267713163034587545031583829271014753900633959510875760881 := rfl
  have hBridge19 : (q11EdgeS002G008082F02LogP5 * (q11EdgeS002G008082F02LogY ^ 2)) = q11EdgeS002G008082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F02LogY ^ 2) 5 q11EdgeS002G008082F02LogP5 q11EdgeS002G008082F02LogP6 q11EdgeS002G008082F02LogP5_exact hBridge19
def q11EdgeS002G008082F02LogPositive : QI := ⟨((1746729645555 : Rat) / 549755813888), ((436682411395 : Rat) / 137438953472)⟩
theorem q11EdgeS002G008082F02LogPositive_exact : logPos q11EdgeS002G008082F02LogArgument q11EdgeS002G008082F02LogK = q11EdgeS002G008082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G008082F02LogArgument q11EdgeS002G008082F02LogK q11EdgeS002G008082F02LogDown q11EdgeS002G008082F02LogUp q11EdgeS002G008082F02LogY q11EdgeS002G008082F02LogH0 q11EdgeS002G008082F02LogP6 q11EdgeS002G008082F02LogPositive
    q11EdgeS002G008082F02LogDown_exact q11EdgeS002G008082F02LogUp_exact q11EdgeS002G008082F02LogY_exact q11EdgeS002G008082F02LogH0_exact q11EdgeS002G008082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F02LogDown = N3.frac (823998079165) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G008082F02LogUp = N3.frac (411999039583) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G008082F02LogY = N3.frac (-275513548611) (1923509706941) := rfl
  have hBridge7 : q11EdgeS002G008082F02LogH0 = N3.frac (38397529241582577975943350504858639712915942732844393718647131441034851179441508679036148350377787638423351226636233279330996) (38133486360359567547021224691402948785051685875684032327478066255855173498238098073342693074270071326453640996793219730127055) := rfl
  have hBridge8 : q11EdgeS002G008082F02LogP6 = N3.frac (191300244951346204664193462217338877448563285323425480275767940469423661521170768717786179387697198354109933504752918170481935482176071921) (2565267078507615094301705168593437196055965348369578919824256715589354790614104160880765954267713163034587545031583829271014753900633959510875760881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (823998079165 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 823998079164 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G008082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1923509706941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1923509706940 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-275513548611 : Int) * 1 < (0 : Int) * 1923509706941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 275513548610 rfl
  have hBridge16 : q11EdgeS002G008082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G008082F02LogY) = N3.frac (275513548611) (1923509706941) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-275513548611) (1923509706941))
  have hInt18 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (38133486360359567547021224691402948785051685875684032327478066255855173498238098073342693074270071326453640996793219730127055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (73350131173653852491756290143667399179678000300274981980140505365405365900934673804896620279552935244634010134564149203872510671745388755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-275513548611 : Int) * (38397529241582577975943350504858639712915942732844393718647131441034851179441508679036148350377787638423351226636233279330996 : Int) * (73350131173653852491756290143667399179678000300274981980140505365405365900934673804896620279552935244634010134564149203872510671745388755 : Int) = (-10579039539243055559745766287902582224227801672682416055101309505435261950572208785272804255158018054733386869577368335618896308005046556 : Int) * 1923509706941 * 38133486360359567547021224691402948785051685875684032327478066255855173498238098073342693074270071326453640996793219730127055 := rfl
  have hBridge22 : (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogH0) = N3.frac (-10579039539243055559745766287902582224227801672682416055101309505435261950572208785272804255158018054733386869577368335618896308005046556) (73350131173653852491756290143667399179678000300274981980140505365405365900934673804896620279552935244634010134564149203872510671745388755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (73350131173653852491756290143667399179678000300274981980140505365405365900934673804896620279552935244634010134564149203872510671745388755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (73350131173653852491756290143667399179678000300274981980140505365405365900934673804896620279552935244634010134564149203872510671745388755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10579039539243055559745766287902582224227801672682416055101309505435261950572208785272804255158018054733386869577368335618896308005046556 : Int) * (73350131173653852491756290143667399179678000300274981980140505365405365900934673804896620279552935244634010134564149203872510671745388755 : Int) = (-21158079078486111119491532575805164448455603345364832110202619010870523901144417570545608510316036109466773739154736671237792616010093112 : Int) * 1 * 73350131173653852491756290143667399179678000300274981980140505365405365900934673804896620279552935244634010134564149203872510671745388755 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogH0)) = N3.frac (-21158079078486111119491532575805164448455603345364832110202619010870523901144417570545608510316036109466773739154736671237792616010093112) (73350131173653852491756290143667399179678000300274981980140505365405365900934673804896620279552935244634010134564149203872510671745388755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2565267078507615094301705168593437196055965348369578919824256715589354790614104160880765954267713163034587545031583829271014753900633959510875760881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4934316126405577949677100987877747378161498668277219720230727370226431019393409911917010837137099154486907642990510452030164166941095664092877094514472701975021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (275513548611 : Int) * (191300244951346204664193462217338877448563285323425480275767940469423661521170768717786179387697198354109933504752918170481935482176071921 : Int) * (4934316126405577949677100987877747378161498668277219720230727370226431019393409911917010837137099154486907642990510452030164166941095664092877094514472701975021 : Int) = (52705809336698929888638620383725186658984912363065448916993812151877910127666692792760020675036278274083576356299720719907179916765882915267465651731 : Int) * 1923509706941 * 2565267078507615094301705168593437196055965348369578919824256715589354790614104160880765954267713163034587545031583829271014753900633959510875760881 := rfl
  have hBridge32 : ((-q11EdgeS002G008082F02LogY) * q11EdgeS002G008082F02LogP6) = N3.frac (52705809336698929888638620383725186658984912363065448916993812151877910127666692792760020675036278274083576356299720719907179916765882915267465651731) (4934316126405577949677100987877747378161498668277219720230727370226431019393409911917010837137099154486907642990510452030164166941095664092877094514472701975021) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1923509706941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-275513548611 : Int) * (-275513548611 : Int) * (3699889592696251703577481 : Int) = (75907715468225860029321 : Int) * 1923509706941 * 1923509706941 := rfl
  have hBridge37 : (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogY) = N3.frac (75907715468225860029321) (3699889592696251703577481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G008082F02LogY ^ 2) = (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogY) := pow_two q11EdgeS002G008082F02LogY
  have hBridge39 : (q11EdgeS002G008082F02LogY ^ 2) = N3.frac (75907715468225860029321) (3699889592696251703577481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3699889592696251703577481 - (75907715468225860029321 : Int) * 1) * (3699889592696251703577481 : Int) = (3623981877228025843548160 : Int) * 1 * 3699889592696251703577481 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G008082F02LogY ^ 2)) = N3.frac (3623981877228025843548160) (3699889592696251703577481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4934316126405577949677100987877747378161498668277219720230727370226431019393409911917010837137099154486907642990510452030164166941095664092877094514472701975021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3699889592696251703577481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4833082655738545942483576261639724642460385774518425433343409343641461652730317022677030447385426020885387260367575025088383080873597762627010675219009959362560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3623981877228025843548160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (52705809336698929888638620383725186658984912363065448916993812151877910127666692792760020675036278274083576356299720719907179916765882915267465651731 : Int) * 3699889592696251703577481 * (4833082655738545942483576261639724642460385774518425433343409343641461652730317022677030447385426020885387260367575025088383080873597762627010675219009959362560 : Int) = (52705809336698929888638620383725186658984912363065448916993812151877910127666692792760020675036278274083576356299720719907179916765882915267465651731 : Int) * 4934316126405577949677100987877747378161498668277219720230727370226431019393409911917010837137099154486907642990510452030164166941095664092877094514472701975021 * (3623981877228025843548160 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G008082F02LogY) * q11EdgeS002G008082F02LogP6) / ((1 : Rat) - (q11EdgeS002G008082F02LogY ^ 2))) = N3.frac (52705809336698929888638620383725186658984912363065448916993812151877910127666692792760020675036278274083576356299720719907179916765882915267465651731) (4833082655738545942483576261639724642460385774518425433343409343641461652730317022677030447385426020885387260367575025088383080873597762627010675219009959362560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4833082655738545942483576261639724642460385774518425433343409343641461652730317022677030447385426020885387260367575025088383080873597762627010675219009959362560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2416541327869272971241788130819862321230192887259212716671704671820730826365158511338515223692713010442693630183787512544191540436798881313505337609504979681280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (52705809336698929888638620383725186658984912363065448916993812151877910127666692792760020675036278274083576356299720719907179916765882915267465651731 : Int) * (2416541327869272971241788130819862321230192887259212716671704671820730826365158511338515223692713010442693630183787512544191540436798881313505337609504979681280 : Int) = (52705809336698929888638620383725186658984912363065448916993812151877910127666692792760020675036278274083576356299720719907179916765882915267465651731 : Int) * 1 * 4833082655738545942483576261639724642460385774518425433343409343641461652730317022677030447385426020885387260367575025088383080873597762627010675219009959362560 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G008082F02LogY) * q11EdgeS002G008082F02LogP6) / ((1 : Rat) - (q11EdgeS002G008082F02LogY ^ 2)))) = N3.frac (52705809336698929888638620383725186658984912363065448916993812151877910127666692792760020675036278274083576356299720719907179916765882915267465651731) (2416541327869272971241788130819862321230192887259212716671704671820730826365158511338515223692713010442693630183787512544191540436798881313505337609504979681280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G008082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G008082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G008082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G008082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((411999039583 : Int) * 1099511627776 - (823998079165 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G008082F02LogUp - q11EdgeS002G008082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (823998079165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (823998079165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (823998079165 : Int) = (1 : Int) * 1099511627776 * (823998079165 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G008082F02LogUp - q11EdgeS002G008082F02LogDown) / q11EdgeS002G008082F02LogDown) = N3.frac (1) (823998079165) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (73350131173653852491756290143667399179678000300274981980140505365405365900934673804896620279552935244634010134564149203872510671745388755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2416541327869272971241788130819862321230192887259212716671704671820730826365158511338515223692713010442693630183787512544191540436798881313505337609504979681280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (26581954606562002683659669439018485533532121759851339883388751390028039090016743624723667460619843114869629932021662637986106944804787694448558713704554776494080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-21158079078486111119491532575805164448455603345364832110202619010870523901144417570545608510316036109466773739154736671237792616010093112 : Int) * 2416541327869272971241788130819862321230192887259212716671704671820730826365158511338515223692713010442693630183787512544191540436798881313505337609504979681280 - (52705809336698929888638620383725186658984912363065448916993812151877910127666692792760020675036278274083576356299720719907179916765882915267465651731 : Int) * 73350131173653852491756290143667399179678000300274981980140505365405365900934673804896620279552935244634010134564149203872510671745388755) * (26581954606562002683659669439018485533532121759851339883388751390028039090016743624723667460619843114869629932021662637986106944804787694448558713704554776494080 : Int) = (-7667649514318875515001284907689997000463799021905714182542501698847737141823952396282988131344488296342223586579992411059236450685185924624536352344380727796433 : Int) * 73350131173653852491756290143667399179678000300274981980140505365405365900934673804896620279552935244634010134564149203872510671745388755 * 2416541327869272971241788130819862321230192887259212716671704671820730826365158511338515223692713010442693630183787512544191540436798881313505337609504979681280 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082F02LogY) * q11EdgeS002G008082F02LogP6) / ((1 : Rat) - (q11EdgeS002G008082F02LogY ^ 2))))) = N3.frac (-7667649514318875515001284907689997000463799021905714182542501698847737141823952396282988131344488296342223586579992411059236450685185924624536352344380727796433) (26581954606562002683659669439018485533532121759851339883388751390028039090016743624723667460619843114869629932021662637986106944804787694448558713704554776494080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G008082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (26581954606562002683659669439018485533532121759851339883388751390028039090016743624723667460619843114869629932021662637986106944804787694448558713704554776494080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (507010547763099721596902264385575972242968020627047345798277881432114393043837425703500127041241514489548300400193455466959132095428232087107824586955161600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7667649514318875515001284907689997000463799021905714182542501698847737141823952396282988131344488296342223586579992411059236450685185924624536352344380727796433 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 26581954606562002683659669439018485533532121759851339883388751390028039090016743624723667460619843114869629932021662637986106944804787694448558713704554776494080) * (507010547763099721596902264385575972242968020627047345798277881432114393043837425703500127041241514489548300400193455466959132095428232087107824586955161600000000000000000000 : Int) = (1610915850300514922085846334566769007616135647557528769551507817161141880359327384335402238652626395721974187209518497478650873184846512502363418887219964319048278936443605811 : Int) * 26581954606562002683659669439018485533532121759851339883388751390028039090016743624723667460619843114869629932021662637986106944804787694448558713704554776494080 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082F02LogY) * q11EdgeS002G008082F02LogP6) / ((1 : Rat) - (q11EdgeS002G008082F02LogY ^ 2))))) + ((q11EdgeS002G008082F02LogK : Rat) * L2.lo)) = N3.frac (1610915850300514922085846334566769007616135647557528769551507817161141880359327384335402238652626395721974187209518497478650873184846512502363418887219964319048278936443605811) (507010547763099721596902264385575972242968020627047345798277881432114393043837425703500127041241514489548300400193455466959132095428232087107824586955161600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (73350131173653852491756290143667399179678000300274981980140505365405365900934673804896620279552935244634010134564149203872510671745388755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2416541327869272971241788130819862321230192887259212716671704671820730826365158511338515223692713010442693630183787512544191540436798881313505337609504979681280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (26581954606562002683659669439018485533532121759851339883388751390028039090016743624723667460619843114869629932021662637986106944804787694448558713704554776494080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-21158079078486111119491532575805164448455603345364832110202619010870523901144417570545608510316036109466773739154736671237792616010093112 : Int) * 2416541327869272971241788130819862321230192887259212716671704671820730826365158511338515223692713010442693630183787512544191540436798881313505337609504979681280 + (52705809336698929888638620383725186658984912363065448916993812151877910127666692792760020675036278274083576356299720719907179916765882915267465651731 : Int) * 73350131173653852491756290143667399179678000300274981980140505365405365900934673804896620279552935244634010134564149203872510671745388755) * (26581954606562002683659669439018485533532121759851339883388751390028039090016743624723667460619843114869629932021662637986106944804787694448558713704554776494080 : Int) = (-7667649513159347709593908450139947352021844915408046110555061822673873274482638373474320889903767841491425464550153731220642594847227966455686928208496483458351 : Int) * 73350131173653852491756290143667399179678000300274981980140505365405365900934673804896620279552935244634010134564149203872510671745388755 * 2416541327869272971241788130819862321230192887259212716671704671820730826365158511338515223692713010442693630183787512544191540436798881313505337609504979681280 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082F02LogY) * q11EdgeS002G008082F02LogP6) / ((1 : Rat) - (q11EdgeS002G008082F02LogY ^ 2))))) = N3.frac (-7667649513159347709593908450139947352021844915408046110555061822673873274482638373474320889903767841491425464550153731220642594847227966455686928208496483458351) (26581954606562002683659669439018485533532121759851339883388751390028039090016743624723667460619843114869629932021662637986106944804787694448558713704554776494080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (26581954606562002683659669439018485533532121759851339883388751390028039090016743624723667460619843114869629932021662637986106944804787694448558713704554776494080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (823998079165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (26581954606562002683659669439018485533532121759851339883388751390028039090016743624723667460619843114869629932021662637986106944804787694448558713704554776494080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7667649513159347709593908450139947352021844915408046110555061822673873274482638373474320889903767841491425464550153731220642594847227966455686928208496483458351 : Int) * 823998079165 + (1 : Int) * 26581954606562002683659669439018485533532121759851339883388751390028039090016743624723667460619843114869629932021662637986106944804787694448558713704554776494080) * (26581954606562002683659669439018485533532121759851339883388751390028039090016743624723667460619843114869629932021662637986106944804787694448558713704554776494080 : Int) = (-7667649513127087980744177542668433611143064640619889260471185037786915932578835127258392262721743253330236576549999226719672551450651006979098646768083693034799 : Int) * 26581954606562002683659669439018485533532121759851339883388751390028039090016743624723667460619843114869629932021662637986106944804787694448558713704554776494080 * 823998079165 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082F02LogY) * q11EdgeS002G008082F02LogP6) / ((1 : Rat) - (q11EdgeS002G008082F02LogY ^ 2))))) + ((q11EdgeS002G008082F02LogUp - q11EdgeS002G008082F02LogDown) / q11EdgeS002G008082F02LogDown)) = N3.frac (-7667649513127087980744177542668433611143064640619889260471185037786915932578835127258392262721743253330236576549999226719672551450651006979098646768083693034799) (26581954606562002683659669439018485533532121759851339883388751390028039090016743624723667460619843114869629932021662637986106944804787694448558713704554776494080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G008082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (26581954606562002683659669439018485533532121759851339883388751390028039090016743624723667460619843114869629932021662637986106944804787694448558713704554776494080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (507010547763099721596902264385575972242968020627047345798277881432114393043837425703500127041241514489548300400193455466959132095428232087107824586955161600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7667649513127087980744177542668433611143064640619889260471185037786915932578835127258392262721743253330236576549999226719672551450651006979098646768083693034799 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 26581954606562002683659669439018485533532121759851339883388751390028039090016743624723667460619843114869629932021662637986106944804787694448558713704554776494080) * (507010547763099721596902264385575972242968020627047345798277881432114393043837425703500127041241514489548300400193455466959132095428232087107824586955161600000000000000000000 : Int) = (1610915850323246465329064129710933539376142222731496461921712309155238214981940547825215777472374869101788437151021877298786219576422196684251393441287976046073822026663537869 : Int) * 26581954606562002683659669439018485533532121759851339883388751390028039090016743624723667460619843114869629932021662637986106944804787694448558713704554776494080 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082F02LogY) * q11EdgeS002G008082F02LogP6) / ((1 : Rat) - (q11EdgeS002G008082F02LogY ^ 2))))) + ((q11EdgeS002G008082F02LogUp - q11EdgeS002G008082F02LogDown) / q11EdgeS002G008082F02LogDown)) + ((q11EdgeS002G008082F02LogK : Rat) * L2.hi)) = N3.frac (1610915850323246465329064129710933539376142222731496461921712309155238214981940547825215777472374869101788437151021877298786219576422196684251393441287976046073822026663537869) (507010547763099721596902264385575972242968020627047345798277881432114393043837425703500127041241514489548300400193455466959132095428232087107824586955161600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (507010547763099721596902264385575972242968020627047345798277881432114393043837425703500127041241514489548300400193455466959132095428232087107824586955161600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3493459291110 : Int) * 507010547763099721596902264385575972242968020627047345798277881432114393043837425703500127041241514489548300400193455466959132095428232087107824586955161600000000000000000000 ≤ (1610915850300514922085846334566769007616135647557528769551507817161141880359327384335402238652626395721974187209518497478650873184846512502363418887219964319048278936443605811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 307151127434174817723251620037349186633617668669860795408717057417287782873632505373150434891562290827084081468769746438777759282081096125158135309919200540403073679502606336 rfl
  have hInt115 : (1610915850300514922085846334566769007616135647557528769551507817161141880359327384335402238652626395721974187209518497478650873184846512502363418887219964319048278936443605811 : Int) * 1099511627776 < ((3493459291110 : Int)+1) * 507010547763099721596902264385575972242968020627047345798277881432114393043837425703500127041241514489548300400193455466959132095428232087107824586955161600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199859420328924903873650644348226785609350351957186550389560824014826610170204920330349692149679223662464218931423709028181372813347135961949689277035961059596926320497393663 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082F02LogY) * q11EdgeS002G008082F02LogP6) / ((1 : Rat) - (q11EdgeS002G008082F02LogY ^ 2))))) + ((q11EdgeS002G008082F02LogK : Rat) * L2.lo))) = N3.frac (3493459291110) 1099511627776 := root129_rdn_cert (3493459291110 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (507010547763099721596902264385575972242968020627047345798277881432114393043837425703500127041241514489548300400193455466959132095428232087107824586955161600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3493459291160 : Int)-1) * 507010547763099721596902264385575972242968020627047345798277881432114393043837425703500127041241514489548300400193455466959132095428232087107824586955161600000000000000000000 < (1610915850323246465329064129710933539376142222731496461921712309155238214981940547825215777472374869101788437151021877298786219576422196684251393441287976046073822026663537869 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 457230400253220670525093568153806192720312476342497445709121930308268571175295508326254030601298334542111288501895240192768694934639482679862027142828135998549796611208249343 rfl
  have hInt119 : (1610915850323246465329064129710933539376142222731496461921712309155238214981940547825215777472374869101788437151021877298786219576422196684251393441287976046073822026663537869 : Int) * 1099511627776 ≤ (3493459291160 : Int) * 507010547763099721596902264385575972242968020627047345798277881432114393043837425703500127041241514489548300400193455466959132095428232087107824586955161600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49780147509879051071808696231769779522655544284549900089155951123845821868541917377246096439943179947437011898298215274190437160788749407245797444127025601450203388791750656 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082F02LogY) * q11EdgeS002G008082F02LogP6) / ((1 : Rat) - (q11EdgeS002G008082F02LogY ^ 2))))) + ((q11EdgeS002G008082F02LogUp - q11EdgeS002G008082F02LogDown) / q11EdgeS002G008082F02LogDown)) + ((q11EdgeS002G008082F02LogK : Rat) * L2.hi))) = N3.frac (3493459291160) 1099511627776 := root129_rup_cert (3493459291160 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G008082F02LogPositive.lo = N3.frac (1746729645555) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G008082F02LogPositive.hi = N3.frac (436682411395) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3493459291110 : Int) * 549755813888 = (1746729645555 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082F02LogY) * q11EdgeS002G008082F02LogP6) / ((1 : Rat) - (q11EdgeS002G008082F02LogY ^ 2))))) + ((q11EdgeS002G008082F02LogK : Rat) * L2.lo))) = q11EdgeS002G008082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3493459291160 : Int) * 137438953472 = (436682411395 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G008082F02LogY * q11EdgeS002G008082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082F02LogY) * q11EdgeS002G008082F02LogP6) / ((1 : Rat) - (q11EdgeS002G008082F02LogY ^ 2))))) + ((q11EdgeS002G008082F02LogUp - q11EdgeS002G008082F02LogDown) / q11EdgeS002G008082F02LogDown)) + ((q11EdgeS002G008082F02LogK : Rat) * L2.hi))) = q11EdgeS002G008082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G008082F02LogValue : QI := ⟨((1746729645555 : Rat) / 549755813888), ((436682411395 : Rat) / 137438953472)⟩
theorem q11EdgeS002G008082F02LogValue_exact : logI q11EdgeS002G008082F02LogArgument = q11EdgeS002G008082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G008082F02LogArgument q11EdgeS002G008082F02LogK q11EdgeS002G008082F02LogPositive q11EdgeS002G008082F02LogValue q11EdgeS002G008082F02LogK_exact q11EdgeS002G008082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F02LogArgument = N3.frac (605092082148869519184962583608923286225368201) (25231619049680380424685904096213230025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25231619049680380424685904096213230025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25231619049680380424685904096213230024999999 rfl
  have hInt7 : (0 : Int) * 25231619049680380424685904096213230025000000 < (605092082148869519184962583608923286225368201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 605092082148869519184962583608923286225368200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G008082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G008082F02LogPositive.lo = N3.frac (1746729645555) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G008082F02LogPositive.hi = N3.frac (436682411395) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G008082F02LogValue.lo = N3.frac (1746729645555) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G008082F02LogValue.hi = N3.frac (436682411395) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1746729645555 : Int) * 549755813888 = (1746729645555 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G008082F02LogPositive.lo = q11EdgeS002G008082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (436682411395 : Int) * 137438953472 = (436682411395 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G008082F02LogPositive.hi = q11EdgeS002G008082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G008082F02AtanMagnitude : Rat := ((24586300364271764279101 : Rat) / 778406414850000000000)
def q11EdgeS002G008082F02AtanReduced : Rat := ((778406414850000000000 : Rat) / 24586300364271764279101)
def q11EdgeS002G008082F02AtanRatio : Rat := ((778406414850000000000 : Rat) / 24586300364271764279101)
def q11EdgeS002G008082F02AtanDown : Rat := ((8702680879 : Rat) / 274877906944)
def q11EdgeS002G008082F02AtanUp : Rat := ((34810723517 : Rat) / 1099511627776)
def q11EdgeS002G008082F02AtanIndex : Nat := 0
theorem q11EdgeS002G008082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G008082F02AtanArgument = q11EdgeS002G008082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G008082F02AtanArgument = N3.frac (24586300364271764279101) (778406414850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (778406414850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778406414849999999999 rfl
  have hInt5 : (0 : Int) * 778406414850000000000 ≤ (24586300364271764279101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24586300364271764279101 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G008082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G008082F02AtanMagnitude = N3.frac (24586300364271764279101) (778406414850000000000) := rfl
  have hInt8 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24586300364271764279101 : Int) * 778406414850000000000 = (24586300364271764279101 : Int) * 778406414850000000000 := rfl
  have hBridge11 : q11EdgeS002G008082F02AtanArgument = q11EdgeS002G008082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G008082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G008082F02AtanMagnitude = q11EdgeS002G008082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G008082F02AtanMagnitude = N3.frac (24586300364271764279101) (778406414850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (778406414850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778406414849999999999 rfl
  have hInt5 : (1 : Int) * 778406414850000000000 < (24586300364271764279101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23807893949421764279100 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G008082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24586300364271764279101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24586300364271764279101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 778406414850000000000 * (24586300364271764279101 : Int) = (778406414850000000000 : Int) * 1 * (24586300364271764279101 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G008082F02AtanMagnitude) = N3.frac (778406414850000000000) (24586300364271764279101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G008082F02AtanReduced = N3.frac (778406414850000000000) (24586300364271764279101) := rfl
  have hInt14 : (24586300364271764279101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24586300364271764279101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (778406414850000000000 : Int) * 24586300364271764279101 = (778406414850000000000 : Int) * 24586300364271764279101 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G008082F02AtanMagnitude) = q11EdgeS002G008082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G008082F02AtanIndex_exact : atIdx q11EdgeS002G008082F02AtanReduced = q11EdgeS002G008082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G008082F02AtanReduced = N3.frac (778406414850000000000) (24586300364271764279101) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24586300364271764279101 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24586300364271764279100 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (778406414850000000000 : Int) * 8 < (1 : Int) * 24586300364271764279101 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18359049045471764279100 rfl
  have hBridge13 : q11EdgeS002G008082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G008082F02AtanIndex]
theorem q11EdgeS002G008082F02AtanRatio_exact : (q11EdgeS002G008082F02AtanReduced - (q11EdgeS002G008082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G008082F02AtanReduced * ((q11EdgeS002G008082F02AtanIndex : Rat) / 4)) = q11EdgeS002G008082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G008082F02AtanReduced = N3.frac (778406414850000000000) (24586300364271764279101) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G008082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G008082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G008082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G008082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24586300364271764279101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24586300364271764279101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((778406414850000000000 : Int) * 1 - (0 : Int) * 24586300364271764279101) * (24586300364271764279101 : Int) = (778406414850000000000 : Int) * 24586300364271764279101 * 1 := rfl
  have hBridge16 : (q11EdgeS002G008082F02AtanReduced - ((q11EdgeS002G008082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (778406414850000000000) (24586300364271764279101) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24586300364271764279101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (778406414850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24586300364271764279101 * 1 := rfl
  have hBridge22 : (q11EdgeS002G008082F02AtanReduced * ((q11EdgeS002G008082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G008082F02AtanReduced * ((q11EdgeS002G008082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24586300364271764279101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24586300364271764279101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (778406414850000000000 : Int) * 1 * (24586300364271764279101 : Int) = (778406414850000000000 : Int) * 24586300364271764279101 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G008082F02AtanReduced - ((q11EdgeS002G008082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G008082F02AtanReduced * ((q11EdgeS002G008082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (778406414850000000000) (24586300364271764279101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G008082F02AtanRatio = N3.frac (778406414850000000000) (24586300364271764279101) := rfl
  have hInt35 : (24586300364271764279101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24586300364271764279101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (778406414850000000000 : Int) * 24586300364271764279101 = (778406414850000000000 : Int) * 24586300364271764279101 := rfl
  have hBridge38 : ((q11EdgeS002G008082F02AtanReduced - ((q11EdgeS002G008082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G008082F02AtanReduced * ((q11EdgeS002G008082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G008082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G008082F02AtanDown_exact : rdn q11EdgeS002G008082F02AtanRatio = q11EdgeS002G008082F02AtanDown := by
  have hBridge1 : q11EdgeS002G008082F02AtanRatio = N3.frac (778406414850000000000) (24586300364271764279101) := rfl
  have hInt2 : 0 < (24586300364271764279101 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (34810723516 : Int) * 24586300364271764279101 ≤ (778406414850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1009367868290031960884 rfl
  have hInt4 : (778406414850000000000 : Int) * 1099511627776 < ((34810723516 : Int)+1) * 24586300364271764279101 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23576932495981732318216 rfl
  have hBridge5 : (rdn q11EdgeS002G008082F02AtanRatio) = N3.frac (34810723516) 1099511627776 := root129_rdn_cert (34810723516 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G008082F02AtanDown = N3.frac (8702680879) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34810723516 : Int) * 274877906944 = (8702680879 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G008082F02AtanRatio) = q11EdgeS002G008082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G008082F02AtanUp_exact : rup q11EdgeS002G008082F02AtanRatio = q11EdgeS002G008082F02AtanUp := by
  have hBridge1 : q11EdgeS002G008082F02AtanRatio = N3.frac (778406414850000000000) (24586300364271764279101) := rfl
  have hInt2 : 0 < (24586300364271764279101 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((34810723517 : Int)-1) * 24586300364271764279101 < (778406414850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009367868290031960883 rfl
  have hInt4 : (778406414850000000000 : Int) * 1099511627776 ≤ (34810723517 : Int) * 24586300364271764279101 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23576932495981732318217 rfl
  have hBridge5 : (rup q11EdgeS002G008082F02AtanRatio) = N3.frac (34810723517) 1099511627776 := root129_rup_cert (34810723517 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G008082F02AtanUp = N3.frac (34810723517) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34810723517 : Int) * 1099511627776 = (34810723517 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G008082F02AtanRatio) = q11EdgeS002G008082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G008082F02AtanH0 : Rat := ((8530147617568010067252690959776055704672668054788101350510671897832197308179633829951313736555368608052267639512696933 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G008082F02AtanH1 : Rat := ((37621800938637402476195846952606411974814060278927349699937222929337304551939811277515529917627 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G008082F02AtanH2 : Rat := ((298718027337255698418432918636296183892067332991497534543347527957725733 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G008082F02AtanH3 : Rat := ((564749815196116822117222791256231182252541581055 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G008082F02AtanH4 : Rat := ((830454871094722147696727 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G008082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G008082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G008082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G008082F02AtanP1 : Rat := ((75736654481712212641 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G008082F02AtanP2 : Rat := ((5736040832082258584778342235488000194881 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G008082F02AtanP3 : Rat := ((434428542592407038995354494777033712704501714454365711690721 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G008082F02AtanP4 : Rat := ((32902164427314929426148975938828392844645838287573727766974370388273893978604161 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G008082F02AtanP5 : Rat := ((2491899858932033385942538815536354757440312989314242850896945375014349571163514493787751107999399201 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G008082F02AtanP6 : Rat := ((188728158618962816793524095729510202802555707905498535644492454485545446572533323690614110717037764751803398012357499841 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G008082F02AtanH6_exact : hsum (-q11EdgeS002G008082F02AtanDown ^ 2) 6 0 = q11EdgeS002G008082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G008082F02AtanDown = N3.frac (8702680879) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8702680879 : Int) * (8702680879 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (75736654481712212641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanDown) = N3.frac (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F02AtanDown ^ 2) = (q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanDown) := pow_two q11EdgeS002G008082F02AtanDown
  have hBridge8 : (q11EdgeS002G008082F02AtanDown ^ 2) = N3.frac (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F02AtanDown ^ 2)) = N3.frac (-75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G008082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G008082F02AtanH5_exact : hsum (-q11EdgeS002G008082F02AtanDown ^ 2) 5 1 = q11EdgeS002G008082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G008082F02AtanDown = N3.frac (8702680879) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8702680879 : Int) * (8702680879 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (75736654481712212641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanDown) = N3.frac (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F02AtanDown ^ 2) = (q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanDown) := pow_two q11EdgeS002G008082F02AtanDown
  have hBridge8 : (q11EdgeS002G008082F02AtanDown ^ 2) = N3.frac (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F02AtanDown ^ 2)) = N3.frac (-75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-75736654481712212641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G008082F02AtanDown ^ 2)) * q11EdgeS002G008082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G008082F02AtanDown ^ 2)) * q11EdgeS002G008082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G008082F02AtanDown ^ 2)) * q11EdgeS002G008082F02AtanH6)) = q11EdgeS002G008082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082F02AtanDown ^ 2) 5 0 q11EdgeS002G008082F02AtanH6 q11EdgeS002G008082F02AtanH5 q11EdgeS002G008082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3fb323ba4956e907 : q11EdgeS002G008082F02AtanH4 = N3.frac (830454871094722147696727) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G008082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F02AtanH4_exact : hsum (-q11EdgeS002G008082F02AtanDown ^ 2) 4 2 = q11EdgeS002G008082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G008082F02AtanDown = N3.frac (8702680879) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8702680879 : Int) * (8702680879 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (75736654481712212641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanDown) = N3.frac (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F02AtanDown ^ 2) = (q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanDown) := pow_two q11EdgeS002G008082F02AtanDown
  have hBridge8 : (q11EdgeS002G008082F02AtanDown ^ 2) = N3.frac (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F02AtanDown ^ 2)) = N3.frac (-75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F02AtanH4 = N3.frac (830454871094722147696727) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3fb323ba4956e907
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-75736654481712212641 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-75736654481712212641 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G008082F02AtanDown ^ 2)) * q11EdgeS002G008082F02AtanH5) = N3.frac (-75736654481712212641) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-75736654481712212641 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830454871094722147696727 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G008082F02AtanDown ^ 2)) * q11EdgeS002G008082F02AtanH5)) = N3.frac (830454871094722147696727) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830454871094722147696727 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830454871094722147696727 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G008082F02AtanDown ^ 2)) * q11EdgeS002G008082F02AtanH5)) = q11EdgeS002G008082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082F02AtanDown ^ 2) 4 1 q11EdgeS002G008082F02AtanH5 q11EdgeS002G008082F02AtanH4 q11EdgeS002G008082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e982cd9928e20171 : q11EdgeS002G008082F02AtanH3 = N3.frac (564749815196116822117222791256231182252541581055) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G008082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F02AtanH3_exact : hsum (-q11EdgeS002G008082F02AtanDown ^ 2) 3 3 = q11EdgeS002G008082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G008082F02AtanDown = N3.frac (8702680879) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8702680879 : Int) * (8702680879 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (75736654481712212641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanDown) = N3.frac (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F02AtanDown ^ 2) = (q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanDown) := pow_two q11EdgeS002G008082F02AtanDown
  have hBridge8 : (q11EdgeS002G008082F02AtanDown ^ 2) = N3.frac (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F02AtanDown ^ 2)) = N3.frac (-75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F02AtanH3 = N3.frac (564749815196116822117222791256231182252541581055) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e982cd9928e20171
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082F02AtanH4 = N3.frac (830454871094722147696727) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3fb323ba4956e907
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-75736654481712212641 : Int) * (830454871094722147696727 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-62895873634755825979778949395555965003726007 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082F02AtanDown ^ 2)) * q11EdgeS002G008082F02AtanH4) = N3.frac (-62895873634755825979778949395555965003726007) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-62895873634755825979778949395555965003726007 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564749815196116822117222791256231182252541581055 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G008082F02AtanDown ^ 2)) * q11EdgeS002G008082F02AtanH4)) = N3.frac (564749815196116822117222791256231182252541581055) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564749815196116822117222791256231182252541581055 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564749815196116822117222791256231182252541581055 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G008082F02AtanDown ^ 2)) * q11EdgeS002G008082F02AtanH4)) = q11EdgeS002G008082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082F02AtanDown ^ 2) 3 2 q11EdgeS002G008082F02AtanH4 q11EdgeS002G008082F02AtanH3 q11EdgeS002G008082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_115e040547253209 : q11EdgeS002G008082F02AtanH2 = N3.frac (298718027337255698418432918636296183892067332991497534543347527957725733) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G008082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F02AtanH2_exact : hsum (-q11EdgeS002G008082F02AtanDown ^ 2) 2 4 = q11EdgeS002G008082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G008082F02AtanDown = N3.frac (8702680879) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8702680879 : Int) * (8702680879 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (75736654481712212641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanDown) = N3.frac (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F02AtanDown ^ 2) = (q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanDown) := pow_two q11EdgeS002G008082F02AtanDown
  have hBridge8 : (q11EdgeS002G008082F02AtanDown ^ 2) = N3.frac (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F02AtanDown ^ 2)) = N3.frac (-75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F02AtanH2 = N3.frac (298718027337255698418432918636296183892067332991497534543347527957725733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_115e040547253209
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082F02AtanH3 = N3.frac (564749815196116822117222791256231182252541581055) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e982cd9928e20171
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-75736654481712212641 : Int) * (564749815196116822117222791256231182252541581055 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-42772261622119124966988929715496203444264873126466625425860497116255 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082F02AtanDown ^ 2)) * q11EdgeS002G008082F02AtanH3) = N3.frac (-42772261622119124966988929715496203444264873126466625425860497116255) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-42772261622119124966988929715496203444264873126466625425860497116255 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298718027337255698418432918636296183892067332991497534543347527957725733 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G008082F02AtanDown ^ 2)) * q11EdgeS002G008082F02AtanH3)) = N3.frac (298718027337255698418432918636296183892067332991497534543347527957725733) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298718027337255698418432918636296183892067332991497534543347527957725733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298718027337255698418432918636296183892067332991497534543347527957725733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G008082F02AtanDown ^ 2)) * q11EdgeS002G008082F02AtanH3)) = q11EdgeS002G008082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082F02AtanDown ^ 2) 2 3 q11EdgeS002G008082F02AtanH3 q11EdgeS002G008082F02AtanH2 q11EdgeS002G008082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bc8c5ece2b8678f9 : q11EdgeS002G008082F02AtanH1 = N3.frac (37621800938637402476195846952606411974814060278927349699937222929337304551939811277515529917627) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G008082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F02AtanH1_exact : hsum (-q11EdgeS002G008082F02AtanDown ^ 2) 1 5 = q11EdgeS002G008082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G008082F02AtanDown = N3.frac (8702680879) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8702680879 : Int) * (8702680879 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (75736654481712212641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanDown) = N3.frac (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F02AtanDown ^ 2) = (q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanDown) := pow_two q11EdgeS002G008082F02AtanDown
  have hBridge8 : (q11EdgeS002G008082F02AtanDown ^ 2) = N3.frac (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F02AtanDown ^ 2)) = N3.frac (-75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F02AtanH1 = N3.frac (37621800938637402476195846952606411974814060278927349699937222929337304551939811277515529917627) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bc8c5ece2b8678f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082F02AtanH2 = N3.frac (298718027337255698418432918636296183892067332991497534543347527957725733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_115e040547253209
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-75736654481712212641 : Int) * (298718027337255698418432918636296183892067332991497534543347527957725733 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-22623904023900398045029369198896441417075636019152211818652574731661867686651052753653590853 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082F02AtanDown ^ 2)) * q11EdgeS002G008082F02AtanH2) = N3.frac (-22623904023900398045029369198896441417075636019152211818652574731661867686651052753653590853) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-22623904023900398045029369198896441417075636019152211818652574731661867686651052753653590853 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37621800938637402476195846952606411974814060278927349699937222929337304551939811277515529917627 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G008082F02AtanDown ^ 2)) * q11EdgeS002G008082F02AtanH2)) = N3.frac (37621800938637402476195846952606411974814060278927349699937222929337304551939811277515529917627) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37621800938637402476195846952606411974814060278927349699937222929337304551939811277515529917627 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37621800938637402476195846952606411974814060278927349699937222929337304551939811277515529917627 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G008082F02AtanDown ^ 2)) * q11EdgeS002G008082F02AtanH2)) = q11EdgeS002G008082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082F02AtanDown ^ 2) 1 4 q11EdgeS002G008082F02AtanH2 q11EdgeS002G008082F02AtanH1 q11EdgeS002G008082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_37ba6b4ca86b45b2 : q11EdgeS002G008082F02AtanH0 = N3.frac (8530147617568010067252690959776055704672668054788101350510671897832197308179633829951313736555368608052267639512696933) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G008082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F02AtanH0_exact : hsum (-q11EdgeS002G008082F02AtanDown ^ 2) 0 6 = q11EdgeS002G008082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G008082F02AtanDown = N3.frac (8702680879) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8702680879 : Int) * (8702680879 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (75736654481712212641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanDown) = N3.frac (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F02AtanDown ^ 2) = (q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanDown) := pow_two q11EdgeS002G008082F02AtanDown
  have hBridge8 : (q11EdgeS002G008082F02AtanDown ^ 2) = N3.frac (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F02AtanDown ^ 2)) = N3.frac (-75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F02AtanH0 = N3.frac (8530147617568010067252690959776055704672668054788101350510671897832197308179633829951313736555368608052267639512696933) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_37ba6b4ca86b45b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082F02AtanH1 = N3.frac (37621800938637402476195846952606411974814060278927349699937222929337304551939811277515529917627) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bc8c5ece2b8678f9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-75736654481712212641 : Int) * (37621800938637402476195846952606411974814060278927349699937222929337304551939811277515529917627 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-2849349338669337156488661911295659989912980972071943516880392524766812960230843083088299268145935409917734638122907 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082F02AtanDown ^ 2)) * q11EdgeS002G008082F02AtanH1) = N3.frac (-2849349338669337156488661911295659989912980972071943516880392524766812960230843083088299268145935409917734638122907) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-2849349338669337156488661911295659989912980972071943516880392524766812960230843083088299268145935409917734638122907 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8530147617568010067252690959776055704672668054788101350510671897832197308179633829951313736555368608052267639512696933 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G008082F02AtanDown ^ 2)) * q11EdgeS002G008082F02AtanH1)) = N3.frac (8530147617568010067252690959776055704672668054788101350510671897832197308179633829951313736555368608052267639512696933) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8530147617568010067252690959776055704672668054788101350510671897832197308179633829951313736555368608052267639512696933 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8530147617568010067252690959776055704672668054788101350510671897832197308179633829951313736555368608052267639512696933 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G008082F02AtanDown ^ 2)) * q11EdgeS002G008082F02AtanH1)) = q11EdgeS002G008082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082F02AtanDown ^ 2) 0 5 q11EdgeS002G008082F02AtanH1 q11EdgeS002G008082F02AtanH0 q11EdgeS002G008082F02AtanH1_exact hBridge33
theorem q11EdgeS002G008082F02AtanP0_exact : (q11EdgeS002G008082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G008082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G008082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G008082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c835996aff289b0f : q11EdgeS002G008082F02AtanP1 = N3.frac (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G008082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F02AtanP1_exact : (q11EdgeS002G008082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G008082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G008082F02AtanP1 = N3.frac (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c835996aff289b0f
  have hBridge2 : q11EdgeS002G008082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G008082F02AtanDown = N3.frac (8702680879) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8702680879 : Int) * (8702680879 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (75736654481712212641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanDown) = N3.frac (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F02AtanDown ^ 2) = (q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanDown) := pow_two q11EdgeS002G008082F02AtanDown
  have hBridge10 : (q11EdgeS002G008082F02AtanDown ^ 2) = N3.frac (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (75736654481712212641 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (75736654481712212641 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F02AtanP0 * (q11EdgeS002G008082F02AtanDown ^ 2)) = N3.frac (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75736654481712212641 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (75736654481712212641 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082F02AtanP0 * (q11EdgeS002G008082F02AtanDown ^ 2)) = q11EdgeS002G008082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F02AtanDown ^ 2) 0 q11EdgeS002G008082F02AtanP0 q11EdgeS002G008082F02AtanP1 q11EdgeS002G008082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_89134ae67da59230 : q11EdgeS002G008082F02AtanP2 = N3.frac (5736040832082258584778342235488000194881) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G008082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F02AtanP2_exact : (q11EdgeS002G008082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G008082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G008082F02AtanP2 = N3.frac (5736040832082258584778342235488000194881) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_89134ae67da59230
  have hBridge2 : q11EdgeS002G008082F02AtanP1 = N3.frac (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c835996aff289b0f
  have hBridge3 : q11EdgeS002G008082F02AtanDown = N3.frac (8702680879) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8702680879 : Int) * (8702680879 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (75736654481712212641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanDown) = N3.frac (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F02AtanDown ^ 2) = (q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanDown) := pow_two q11EdgeS002G008082F02AtanDown
  have hBridge10 : (q11EdgeS002G008082F02AtanDown ^ 2) = N3.frac (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75736654481712212641 : Int) * (75736654481712212641 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (5736040832082258584778342235488000194881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F02AtanP1 * (q11EdgeS002G008082F02AtanDown ^ 2)) = N3.frac (5736040832082258584778342235488000194881) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5736040832082258584778342235488000194881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (5736040832082258584778342235488000194881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082F02AtanP1 * (q11EdgeS002G008082F02AtanDown ^ 2)) = q11EdgeS002G008082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F02AtanDown ^ 2) 1 q11EdgeS002G008082F02AtanP1 q11EdgeS002G008082F02AtanP2 q11EdgeS002G008082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8824c0d515fd8f17 : q11EdgeS002G008082F02AtanP3 = N3.frac (434428542592407038995354494777033712704501714454365711690721) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G008082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F02AtanP3_exact : (q11EdgeS002G008082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G008082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G008082F02AtanP3 = N3.frac (434428542592407038995354494777033712704501714454365711690721) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8824c0d515fd8f17
  have hBridge2 : q11EdgeS002G008082F02AtanP2 = N3.frac (5736040832082258584778342235488000194881) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_89134ae67da59230
  have hBridge3 : q11EdgeS002G008082F02AtanDown = N3.frac (8702680879) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8702680879 : Int) * (8702680879 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (75736654481712212641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanDown) = N3.frac (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F02AtanDown ^ 2) = (q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanDown) := pow_two q11EdgeS002G008082F02AtanDown
  have hBridge10 : (q11EdgeS002G008082F02AtanDown ^ 2) = N3.frac (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5736040832082258584778342235488000194881 : Int) * (75736654481712212641 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (434428542592407038995354494777033712704501714454365711690721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F02AtanP2 * (q11EdgeS002G008082F02AtanDown ^ 2)) = N3.frac (434428542592407038995354494777033712704501714454365711690721) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (434428542592407038995354494777033712704501714454365711690721 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (434428542592407038995354494777033712704501714454365711690721 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082F02AtanP2 * (q11EdgeS002G008082F02AtanDown ^ 2)) = q11EdgeS002G008082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F02AtanDown ^ 2) 2 q11EdgeS002G008082F02AtanP2 q11EdgeS002G008082F02AtanP3 q11EdgeS002G008082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_570264c4dc50adf8 : q11EdgeS002G008082F02AtanP4 = N3.frac (32902164427314929426148975938828392844645838287573727766974370388273893978604161) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G008082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F02AtanP4_exact : (q11EdgeS002G008082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G008082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G008082F02AtanP4 = N3.frac (32902164427314929426148975938828392844645838287573727766974370388273893978604161) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_570264c4dc50adf8
  have hBridge2 : q11EdgeS002G008082F02AtanP3 = N3.frac (434428542592407038995354494777033712704501714454365711690721) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8824c0d515fd8f17
  have hBridge3 : q11EdgeS002G008082F02AtanDown = N3.frac (8702680879) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8702680879 : Int) * (8702680879 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (75736654481712212641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanDown) = N3.frac (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F02AtanDown ^ 2) = (q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanDown) := pow_two q11EdgeS002G008082F02AtanDown
  have hBridge10 : (q11EdgeS002G008082F02AtanDown ^ 2) = N3.frac (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (434428542592407038995354494777033712704501714454365711690721 : Int) * (75736654481712212641 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (32902164427314929426148975938828392844645838287573727766974370388273893978604161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F02AtanP3 * (q11EdgeS002G008082F02AtanDown ^ 2)) = N3.frac (32902164427314929426148975938828392844645838287573727766974370388273893978604161) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32902164427314929426148975938828392844645838287573727766974370388273893978604161 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (32902164427314929426148975938828392844645838287573727766974370388273893978604161 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082F02AtanP3 * (q11EdgeS002G008082F02AtanDown ^ 2)) = q11EdgeS002G008082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F02AtanDown ^ 2) 3 q11EdgeS002G008082F02AtanP3 q11EdgeS002G008082F02AtanP4 q11EdgeS002G008082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a3de24573c54aef0 : q11EdgeS002G008082F02AtanP5 = N3.frac (2491899858932033385942538815536354757440312989314242850896945375014349571163514493787751107999399201) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G008082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F02AtanP5_exact : (q11EdgeS002G008082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G008082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G008082F02AtanP5 = N3.frac (2491899858932033385942538815536354757440312989314242850896945375014349571163514493787751107999399201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a3de24573c54aef0
  have hBridge2 : q11EdgeS002G008082F02AtanP4 = N3.frac (32902164427314929426148975938828392844645838287573727766974370388273893978604161) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_570264c4dc50adf8
  have hBridge3 : q11EdgeS002G008082F02AtanDown = N3.frac (8702680879) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8702680879 : Int) * (8702680879 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (75736654481712212641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanDown) = N3.frac (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F02AtanDown ^ 2) = (q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanDown) := pow_two q11EdgeS002G008082F02AtanDown
  have hBridge10 : (q11EdgeS002G008082F02AtanDown ^ 2) = N3.frac (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32902164427314929426148975938828392844645838287573727766974370388273893978604161 : Int) * (75736654481712212641 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (2491899858932033385942538815536354757440312989314242850896945375014349571163514493787751107999399201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F02AtanP4 * (q11EdgeS002G008082F02AtanDown ^ 2)) = N3.frac (2491899858932033385942538815536354757440312989314242850896945375014349571163514493787751107999399201) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2491899858932033385942538815536354757440312989314242850896945375014349571163514493787751107999399201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (2491899858932033385942538815536354757440312989314242850896945375014349571163514493787751107999399201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082F02AtanP4 * (q11EdgeS002G008082F02AtanDown ^ 2)) = q11EdgeS002G008082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F02AtanDown ^ 2) 4 q11EdgeS002G008082F02AtanP4 q11EdgeS002G008082F02AtanP5 q11EdgeS002G008082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dd428b4b66b44ab2 : q11EdgeS002G008082F02AtanP6 = N3.frac (188728158618962816793524095729510202802555707905498535644492454485545446572533323690614110717037764751803398012357499841) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G008082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F02AtanP6_exact : (q11EdgeS002G008082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G008082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G008082F02AtanP6 = N3.frac (188728158618962816793524095729510202802555707905498535644492454485545446572533323690614110717037764751803398012357499841) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_dd428b4b66b44ab2
  have hBridge2 : q11EdgeS002G008082F02AtanP5 = N3.frac (2491899858932033385942538815536354757440312989314242850896945375014349571163514493787751107999399201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a3de24573c54aef0
  have hBridge3 : q11EdgeS002G008082F02AtanDown = N3.frac (8702680879) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8702680879 : Int) * (8702680879 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (75736654481712212641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanDown) = N3.frac (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F02AtanDown ^ 2) = (q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanDown) := pow_two q11EdgeS002G008082F02AtanDown
  have hBridge10 : (q11EdgeS002G008082F02AtanDown ^ 2) = N3.frac (75736654481712212641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2491899858932033385942538815536354757440312989314242850896945375014349571163514493787751107999399201 : Int) * (75736654481712212641 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (188728158618962816793524095729510202802555707905498535644492454485545446572533323690614110717037764751803398012357499841 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F02AtanP5 * (q11EdgeS002G008082F02AtanDown ^ 2)) = N3.frac (188728158618962816793524095729510202802555707905498535644492454485545446572533323690614110717037764751803398012357499841) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (188728158618962816793524095729510202802555707905498535644492454485545446572533323690614110717037764751803398012357499841 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (188728158618962816793524095729510202802555707905498535644492454485545446572533323690614110717037764751803398012357499841 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082F02AtanP5 * (q11EdgeS002G008082F02AtanDown ^ 2)) = q11EdgeS002G008082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F02AtanDown ^ 2) 5 q11EdgeS002G008082F02AtanP5 q11EdgeS002G008082F02AtanP6 q11EdgeS002G008082F02AtanP5_exact hBridge19
def q11EdgeS002G008082F02AtanSeries : QI := ⟨((72917644036754154464167215966824668924132201434772884119544407090393372757827762867419001480338874602472953840241868238945968220012553591136612337382041 : Rat) / (45045 * 2 ^ 494)), ((72917644038849543297046650855232441938386778862561959531341594016661609551894307525741513674159536028475940720541621293581328774713717445158830501727591 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G008082F02AtanShifted : QI := ⟨((72917644036754154464167215966824668924132201434772884119544407090393372757827762867419001480338874602472953840241868238945968220012553591136612337382041 : Rat) / (45045 * 2 ^ 494)), ((72917644038849543297046650855232441938386778862561959531341594016661609551894307525741513674159536028475940720541621293581328774713717445158830501727591 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G008082F02AtanPositive : QI := ⟨((67635476757919370689606279320692750300537816969190627386829841509360023895062738908659995377615887883020731226761301511917438242738140534633658101462001686523809789813 : Rat) / (859165191650390625 * 2 ^ 494)), ((67635476757959337060082028465402309391147967546272813384021811013746573016809646487519352172777780403772617495282636028708237004860981476673884834885372476305152510091 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G008082F02AtanValue : QI := ⟨((1692309726703 : Rat) / 1099511627776), ((1692309726705 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d946ec3c903ba7cc : q11EdgeS002G008082F02AtanSeries.lo = N3.frac (72917644036754154464167215966824668924132201434772884119544407090393372757827762867419001480338874602472953840241868238945968220012553591136612337382041) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G008082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_75f6a953ff229fc9 : q11EdgeS002G008082F02AtanSeries.hi = N3.frac (72917644038849543297046650855232441938386778862561959531341594016661609551894307525741513674159536028475940720541621293581328774713717445158830501727591) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G008082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F02AtanSeries_exact : atser q11EdgeS002G008082F02AtanRatio = q11EdgeS002G008082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G008082F02AtanRatio q11EdgeS002G008082F02AtanDown q11EdgeS002G008082F02AtanUp q11EdgeS002G008082F02AtanH0 q11EdgeS002G008082F02AtanP6 q11EdgeS002G008082F02AtanSeries
    q11EdgeS002G008082F02AtanDown_exact q11EdgeS002G008082F02AtanUp_exact q11EdgeS002G008082F02AtanH0_exact q11EdgeS002G008082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F02AtanDown = N3.frac (8702680879) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G008082F02AtanUp = N3.frac (34810723517) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G008082F02AtanH0 = N3.frac (8530147617568010067252690959776055704672668054788101350510671897832197308179633829951313736555368608052267639512696933) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_37ba6b4ca86b45b2
  have hBridge7 : q11EdgeS002G008082F02AtanP6 = N3.frac (188728158618962816793524095729510202802555707905498535644492454485545446572533323690614110717037764751803398012357499841) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_dd428b4b66b44ab2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (8702680879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8702680879 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G008082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (8702680879 : Int) * (8530147617568010067252690959776055704672668054788101350510671897832197308179633829951313736555368608052267639512696933 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (74235152566456525694359497676939238103093699234318534019803301210706905064450169629138835556050449710093315018977612476541044107 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanH0) = N3.frac (74235152566456525694359497676939238103093699234318534019803301210706905064450169629138835556050449710093315018977612476541044107) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8702680879 : Int) * (188728158618962816793524095729510202802555707905498535644492454485545446572533323690614110717037764751803398012357499841 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1642440937342126752520982238930973997965213771521491245115824425311134139772301842672625133104753534826419612649370219578516240239 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanP6) = N3.frac (1642440937342126752520982238930973997965213771521491245115824425311134139772301842672625133104753534826419612649370219578516240239) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1642440937342126752520982238930973997965213771521491245115824425311134139772301842672625133104753534826419612649370219578516240239 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1642440937342126752520982238930973997965213771521491245115824425311134139772301842672625133104753534826419612649370219578516240239 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanP6) / (13 : Rat)) = N3.frac (1642440937342126752520982238930973997965213771521491245115824425311134139772301842672625133104753534826419612649370219578516240239) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((74235152566456525694359497676939238103093699234318534019803301210706905064450169629138835556050449710093315018977612476541044107 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1642440937342126752520982238930973997965213771521491245115824425311134139772301842672625133104753534826419612649370219578516240239 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (72917644036754154464167215966824668924132201434772884119544407090393372757827762867419001480338874602472953840241868238945968220012553591136612337382041 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanH0) - ((q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanP6) / (13 : Rat))) = N3.frac (72917644036754154464167215966824668924132201434772884119544407090393372757827762867419001480338874602472953840241868238945968220012553591136612337382041) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((74235152566456525694359497676939238103093699234318534019803301210706905064450169629138835556050449710093315018977612476541044107 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1642440937342126752520982238930973997965213771521491245115824425311134139772301842672625133104753534826419612649370219578516240239 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (72917644036754154475549331662605607319102608350564533925443338527037307086480426134825161068960926372194246012657810235293056135672689212815729882238311 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanH0) + ((q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanP6) / (13 : Rat))) = N3.frac (72917644036754154475549331662605607319102608350564533925443338527037307086480426134825161068960926372194246012657810235293056135672689212815729882238311) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((34810723517 : Int) * 274877906944 - (8702680879 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G008082F02AtanUp - q11EdgeS002G008082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((72917644036754154475549331662605607319102608350564533925443338527037307086480426134825161068960926372194246012657810235293056135672689212815729882238311 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (72917644038849543297046650855232441938386778862561959531341594016661609551894307525741513674159536028475940720541621293581328774713717445158830501727591 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanH0) + ((q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G008082F02AtanUp - q11EdgeS002G008082F02AtanDown)) = N3.frac (72917644038849543297046650855232441938386778862561959531341594016661609551894307525741513674159536028475940720541621293581328774713717445158830501727591) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G008082F02AtanSeries.lo = N3.frac (72917644036754154464167215966824668924132201434772884119544407090393372757827762867419001480338874602472953840241868238945968220012553591136612337382041) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d946ec3c903ba7cc
  have hBridge52 : q11EdgeS002G008082F02AtanSeries.hi = N3.frac (72917644038849543297046650855232441938386778862561959531341594016661609551894307525741513674159536028475940720541621293581328774713717445158830501727591) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_75f6a953ff229fc9
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (72917644036754154464167215966824668924132201434772884119544407090393372757827762867419001480338874602472953840241868238945968220012553591136612337382041 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (72917644036754154464167215966824668924132201434772884119544407090393372757827762867419001480338874602472953840241868238945968220012553591136612337382041 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanH0) - ((q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanP6) / (13 : Rat))) = q11EdgeS002G008082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (72917644038849543297046650855232441938386778862561959531341594016661609551894307525741513674159536028475940720541621293581328774713717445158830501727591 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (72917644038849543297046650855232441938386778862561959531341594016661609551894307525741513674159536028475940720541621293581328774713717445158830501727591 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanH0) + ((q11EdgeS002G008082F02AtanDown * q11EdgeS002G008082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G008082F02AtanUp - q11EdgeS002G008082F02AtanDown)) = q11EdgeS002G008082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f0b3ce1f23d26031 : q11EdgeS002G008082F02AtanShifted.lo = N3.frac (72917644036754154464167215966824668924132201434772884119544407090393372757827762867419001480338874602472953840241868238945968220012553591136612337382041) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G008082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_53c03e4d6502c402 : q11EdgeS002G008082F02AtanShifted.hi = N3.frac (72917644038849543297046650855232441938386778862561959531341594016661609551894307525741513674159536028475940720541621293581328774713717445158830501727591) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G008082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F02AtanShifted_exact : atanS q11EdgeS002G008082F02AtanReduced = q11EdgeS002G008082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G008082F02AtanReduced q11EdgeS002G008082F02AtanRatio q11EdgeS002G008082F02AtanIndex q11EdgeS002G008082F02AtanSeries q11EdgeS002G008082F02AtanShifted
    q11EdgeS002G008082F02AtanIndex_exact q11EdgeS002G008082F02AtanRatio_exact q11EdgeS002G008082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F02AtanSeries.lo = N3.frac (72917644036754154464167215966824668924132201434772884119544407090393372757827762867419001480338874602472953840241868238945968220012553591136612337382041) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d946ec3c903ba7cc
  have hBridge5 : q11EdgeS002G008082F02AtanSeries.hi = N3.frac (72917644038849543297046650855232441938386778862561959531341594016661609551894307525741513674159536028475940720541621293581328774713717445158830501727591) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_75f6a953ff229fc9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (72917644036754154464167215966824668924132201434772884119544407090393372757827762867419001480338874602472953840241868238945968220012553591136612337382041 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (72917644036754154464167215966824668924132201434772884119544407090393372757827762867419001480338874602472953840241868238945968220012553591136612337382041 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G008082F02AtanSeries.lo) = N3.frac (72917644036754154464167215966824668924132201434772884119544407090393372757827762867419001480338874602472953840241868238945968220012553591136612337382041) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (72917644038849543297046650855232441938386778862561959531341594016661609551894307525741513674159536028475940720541621293581328774713717445158830501727591 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (72917644038849543297046650855232441938386778862561959531341594016661609551894307525741513674159536028475940720541621293581328774713717445158830501727591 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G008082F02AtanSeries.hi) = N3.frac (72917644038849543297046650855232441938386778862561959531341594016661609551894307525741513674159536028475940720541621293581328774713717445158830501727591) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G008082F02AtanShifted.lo = N3.frac (72917644036754154464167215966824668924132201434772884119544407090393372757827762867419001480338874602472953840241868238945968220012553591136612337382041) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f0b3ce1f23d26031
  have hBridge17 : q11EdgeS002G008082F02AtanShifted.hi = N3.frac (72917644038849543297046650855232441938386778862561959531341594016661609551894307525741513674159536028475940720541621293581328774713717445158830501727591) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_53c03e4d6502c402
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (72917644036754154464167215966824668924132201434772884119544407090393372757827762867419001480338874602472953840241868238945968220012553591136612337382041 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (72917644036754154464167215966824668924132201434772884119544407090393372757827762867419001480338874602472953840241868238945968220012553591136612337382041 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G008082F02AtanSeries.lo) = q11EdgeS002G008082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (72917644038849543297046650855232441938386778862561959531341594016661609551894307525741513674159536028475940720541621293581328774713717445158830501727591 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (72917644038849543297046650855232441938386778862561959531341594016661609551894307525741513674159536028475940720541621293581328774713717445158830501727591 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G008082F02AtanSeries.hi) = q11EdgeS002G008082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G008082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7570d479397d8faa : q11EdgeS002G008082F02AtanPositive.lo = N3.frac (67635476757919370689606279320692750300537816969190627386829841509360023895062738908659995377615887883020731226761301511917438242738140534633658101462001686523809789813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G008082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_40be29780f854e89 : q11EdgeS002G008082F02AtanPositive.hi = N3.frac (67635476757959337060082028465402309391147967546272813384021811013746573016809646487519352172777780403772617495282636028708237004860981476673884834885372476305152510091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G008082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F02AtanPositive_exact : atanP q11EdgeS002G008082F02AtanMagnitude = q11EdgeS002G008082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G008082F02AtanMagnitude q11EdgeS002G008082F02AtanReduced q11EdgeS002G008082F02AtanShifted q11EdgeS002G008082F02AtanPositive
    q11EdgeS002G008082F02AtanReduced_exact q11EdgeS002G008082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F02AtanMagnitude = N3.frac (24586300364271764279101) (778406414850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (778406414850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778406414849999999999 rfl
  have hInt7 : (1 : Int) * 778406414850000000000 < (24586300364271764279101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23807893949421764279100 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G008082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G008082F02AtanShifted.lo = N3.frac (72917644036754154464167215966824668924132201434772884119544407090393372757827762867419001480338874602472953840241868238945968220012553591136612337382041) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f0b3ce1f23d26031
  have hBridge24 : q11EdgeS002G008082F02AtanShifted.hi = N3.frac (72917644038849543297046650855232441938386778862561959531341594016661609551894307525741513674159536028475940720541621293581328774713717445158830501727591) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_53c03e4d6502c402
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (72917644038849543297046650855232441938386778862561959531341594016661609551894307525741513674159536028475940720541621293581328774713717445158830501727591 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67635476757919370689606279320692750300537816969190627386829841509360023895062738908659995377615887883020731226761301511917438242738140534633658101462001686523809789813 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G008082F02AtanShifted.hi) = N3.frac (67635476757919370689606279320692750300537816969190627386829841509360023895062738908659995377615887883020731226761301511917438242738140534633658101462001686523809789813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (72917644036754154464167215966824668924132201434772884119544407090393372757827762867419001480338874602472953840241868238945968220012553591136612337382041 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67635476757959337060082028465402309391147967546272813384021811013746573016809646487519352172777780403772617495282636028708237004860981476673884834885372476305152510091 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G008082F02AtanShifted.lo) = N3.frac (67635476757959337060082028465402309391147967546272813384021811013746573016809646487519352172777780403772617495282636028708237004860981476673884834885372476305152510091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G008082F02AtanPositive.lo = N3.frac (67635476757919370689606279320692750300537816969190627386829841509360023895062738908659995377615887883020731226761301511917438242738140534633658101462001686523809789813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7570d479397d8faa
  have hBridge46 : q11EdgeS002G008082F02AtanPositive.hi = N3.frac (67635476757959337060082028465402309391147967546272813384021811013746573016809646487519352172777780403772617495282636028708237004860981476673884834885372476305152510091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_40be29780f854e89
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (67635476757919370689606279320692750300537816969190627386829841509360023895062738908659995377615887883020731226761301511917438242738140534633658101462001686523809789813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67635476757919370689606279320692750300537816969190627386829841509360023895062738908659995377615887883020731226761301511917438242738140534633658101462001686523809789813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G008082F02AtanShifted.hi) = q11EdgeS002G008082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (67635476757959337060082028465402309391147967546272813384021811013746573016809646487519352172777780403772617495282636028708237004860981476673884834885372476305152510091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67635476757959337060082028465402309391147967546272813384021811013746573016809646487519352172777780403772617495282636028708237004860981476673884834885372476305152510091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G008082F02AtanShifted.lo) = q11EdgeS002G008082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G008082F02AtanValue_exact : atanI q11EdgeS002G008082F02AtanArgument = q11EdgeS002G008082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G008082F02AtanArgument q11EdgeS002G008082F02AtanMagnitude q11EdgeS002G008082F02AtanPositive q11EdgeS002G008082F02AtanValue
    q11EdgeS002G008082F02AtanMagnitude_exact q11EdgeS002G008082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F02AtanArgument = N3.frac (24586300364271764279101) (778406414850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (778406414850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778406414849999999999 rfl
  have hInt7 : (0 : Int) * 778406414850000000000 ≤ (24586300364271764279101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24586300364271764279101 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G008082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G008082F02AtanPositive.lo = N3.frac (67635476757919370689606279320692750300537816969190627386829841509360023895062738908659995377615887883020731226761301511917438242738140534633658101462001686523809789813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7570d479397d8faa
  have hBridge10 : q11EdgeS002G008082F02AtanPositive.hi = N3.frac (67635476757959337060082028465402309391147967546272813384021811013746573016809646487519352172777780403772617495282636028708237004860981476673884834885372476305152510091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_40be29780f854e89
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1692309726703 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (67635476757919370689606279320692750300537816969190627386829841509360023895062738908659995377615887883020731226761301511917438242738140534633658101462001686523809789813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19998606932146179779328250833476015767958484010698269195975405765502260364957475328152292258660521066250673954056941290591412901227038122959784324251384978296052645888 rfl
  have hInt13 : (67635476757919370689606279320692750300537816969190627386829841509360023895062738908659995377615887883020731226761301511917438242738140534633658101462001686523809789813 : Int) * 1099511627776 < ((1692309726703 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23944881645661279615229263921534351807805767031909113769790445873974261502272631658822454120244165134028827331056734124510291493920943380672040981348615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G008082F02AtanPositive.lo) = N3.frac (1692309726703) 1099511627776 := root129_rdn_cert (1692309726703 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1692309726705 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (67635476757959337060082028465402309391147967546272813384021811013746573016809646487519352172777780403772617495282636028708237004860981476673884834885372476305152510091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19998607412428330017417830542490586228294319273027041153616151297351291223609843557996592816422165390286315809408816476420365958266022757769601051946226466087675887615 rfl
  have hInt17 : (67635476757959337060082028465402309391147967546272813384021811013746573016809646487519352172777780403772617495282636028708237004860981476673884834885372476305152510091 : Int) * 1099511627776 ≤ (1692309726705 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23944881165379129377139684212519781347469931769580341812149700342125230643620263428978153562482520809993185475704858938681338436881958745862224253653773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G008082F02AtanPositive.hi) = N3.frac (1692309726705) 1099511627776 := root129_rup_cert (1692309726705 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G008082F02AtanValue.lo = N3.frac (1692309726703) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G008082F02AtanValue.hi = N3.frac (1692309726705) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1692309726703 : Int) * 1099511627776 = (1692309726703 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G008082F02AtanPositive.lo) = q11EdgeS002G008082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1692309726705 : Int) * 1099511627776 = (1692309726705 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G008082F02AtanPositive.hi) = q11EdgeS002G008082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G008082F02 : EV := ⟨⟨((1715073576197 : Rat) / 549755813888), ((1715073576259 : Rat) / 549755813888)⟩, ⟨((1746729645555 : Rat) / 1099511627776), ((436682411395 : Rat) / 274877906944)⟩, ⟨((1692309726703 : Rat) / 1099511627776), ((1692309726705 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G008082F02AtU_exact : edge q11EdgeS002G008082F02U q11EdgeS002G008082Y = q11EdgeS002G008082F02 := by
  refine q11Edge082_exact q11EdgeS002G008082F02U q11EdgeS002G008082Y q11EdgeS002G008082F02LogArgument q11EdgeS002G008082F02AtanArgument q11EdgeS002G008082F02LogValue q11EdgeS002G008082F02AtanValue q11EdgeS002G008082F02
    q11EdgeS002G008082F02LogArgument_exact q11EdgeS002G008082F02AtanArgument_exact q11EdgeS002G008082F02LogValue_exact q11EdgeS002G008082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F02U = N3.frac (24586300364271764279101) (5023108504669233245000) := rfl
  have hBridge5 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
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
  have hInt17 : 0 < (5023108504669233245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5023108504669233244999 rfl
  have hInt18 : (0 : Int) * 5023108504669233245000 ≤ (24586300364271764279101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24586300364271764279101 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G008082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1004621700933846649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1004621700933846648 rfl
  have hInt22 : (0 : Int) * 1004621700933846649 ≤ (155681282970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155681282970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G008082F02LogValue.lo = N3.frac (1746729645555) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G008082F02LogValue.hi = N3.frac (436682411395) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1746729645555 : Int) * (1099511627776 : Int) = (1746729645555 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F02LogValue.lo) = N3.frac (1746729645555) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (436682411395 : Int) * (274877906944 : Int) = (436682411395 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F02LogValue.hi) = N3.frac (436682411395) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G008082F02AtanValue.lo = N3.frac (1692309726703) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G008082F02AtanValue.hi = N3.frac (1692309726705) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1746729645555 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (647218017779 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F02LogValue.lo) - (1 : Rat)) = N3.frac (647218017779) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5522966208464337941675764613120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24586300364271764279101 : Int) * (647218017779 : Int) * (5522966208464337941675764613120000 : Int) = (15912696586283076909578888136136679 : Int) * 5023108504669233245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F02LogValue.lo) - (1 : Rat))) = N3.frac (15912696586283076909578888136136679) (5522966208464337941675764613120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (155681282970000000 : Int) * (1692309726703 : Int) * (8629634700725528033868382208 : Int) = (2058288667466664907405546875 : Int) * 1004621700933846649 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G008082Y * q11EdgeS002G008082F02AtanValue.lo) = N3.frac (2058288667466664907405546875) (8629634700725528033868382208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5522966208464337941675764613120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5522966208464337941675764613120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15912696586283076909578888136136679 : Int) * 8629634700725528033868382208 + (2058288667466664907405546875 : Int) * 5522966208464337941675764613120000) * (5522966208464337941675764613120000 : Int) = (17230001333461742450318438136136679 : Int) * 5522966208464337941675764613120000 * 8629634700725528033868382208 := rfl
  have hBridge57 : ((q11EdgeS002G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082F02AtanValue.lo)) = N3.frac (17230001333461742450318438136136679) (5522966208464337941675764613120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((436682411395 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (161804504451 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F02LogValue.hi) - (1 : Rat)) = N3.frac (161804504451) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1380741552116084485418941153280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24586300364271764279101 : Int) * (161804504451 : Int) * (1380741552116084485418941153280000 : Int) = (3978174146724433604671420560778551 : Int) * 5023108504669233245000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F02LogValue.hi) - (1 : Rat))) = N3.frac (3978174146724433604671420560778551) (1380741552116084485418941153280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (155681282970000000 : Int) * (1692309726705 : Int) * (8629634700725528033868382208 : Int) = (2058288667469097427451953125 : Int) * 1004621700933846649 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G008082Y * q11EdgeS002G008082F02AtanValue.hi) = N3.frac (2058288667469097427451953125) (8629634700725528033868382208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1380741552116084485418941153280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1380741552116084485418941153280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3978174146724433604671420560778551 : Int) * 8629634700725528033868382208 + (2058288667469097427451953125 : Int) * 1380741552116084485418941153280000) * (1380741552116084485418941153280000 : Int) = (4307500333519489193063733060778551 : Int) * 1380741552116084485418941153280000 * 8629634700725528033868382208 := rfl
  have hBridge77 : ((q11EdgeS002G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082F02AtanValue.hi)) = N3.frac (4307500333519489193063733060778551) (1380741552116084485418941153280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5522966208464337941675764613120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3430147152394 : Int) * 5522966208464337941675764613120000 ≤ (17230001333461742450318438136136679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4935248231289480473394323499515904 rfl
  have hInt80 : (17230001333461742450318438136136679 : Int) * 1099511627776 < ((3430147152394 : Int)+1) * 5522966208464337941675764613120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 587717977174857468281441113604095 rfl
  have hBridge81 : (rdn ((q11EdgeS002G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082F02AtanValue.lo))) = N3.frac (3430147152394) 1099511627776 := root129_rdn_cert (3430147152394 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1380741552116084485418941153280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3430147152518 : Int)-1) * 1380741552116084485418941153280000 < (4307500333519489193063733060778551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 786304190363663427191317070872575 rfl
  have hInt84 : (4307500333519489193063733060778551 : Int) * 1099511627776 ≤ (3430147152518 : Int) * 1380741552116084485418941153280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 594437361752421058227624082407424 rfl
  have hBridge85 : (rup ((q11EdgeS002G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082F02AtanValue.hi))) = N3.frac (3430147152518) 1099511627776 := root129_rup_cert (3430147152518 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G008082F02.g.lo = N3.frac (1715073576197) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3430147152394 : Int) * 549755813888 = (1715073576197 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082F02AtanValue.lo))) = q11EdgeS002G008082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G008082F02.g.hi = N3.frac (1715073576259) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3430147152518 : Int) * 549755813888 = (1715073576259 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082F02AtanValue.hi))) = q11EdgeS002G008082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G008082F02.l.lo = N3.frac (1746729645555) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1746729645555 : Int) * 1099511627776 = (1746729645555 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F02LogValue.lo) = q11EdgeS002G008082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G008082F02.l.hi = N3.frac (436682411395) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (436682411395 : Int) * 274877906944 = (436682411395 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F02LogValue.hi) = q11EdgeS002G008082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G008082F02.a.lo = N3.frac (1692309726703) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1692309726703 : Int) * 1099511627776 = (1692309726703 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G008082F02AtanValue.lo = q11EdgeS002G008082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G008082F02.a.hi = N3.frac (1692309726705) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1692309726705 : Int) * 1099511627776 = (1692309726705 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G008082F02AtanValue.hi = q11EdgeS002G008082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G008082F02_exact : edge (q11EdgeS002G008082X + frequencyEdge 2) q11EdgeS002G008082Y = q11EdgeS002G008082F02 := by
  rw [q11EdgeS002G008082F02U_exact]
  exact q11EdgeS002G008082F02AtU_exact

end Li2Lean.P0.Q11Data
end
