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
def q11EdgeS002G008082P00U : Rat := ((10772751976431372855351 : Rat) / 5023108504669233245000)
def q11EdgeS002G008082P00LogArgument : Rat := ((116658101692385680436459077387485674769333201 : Rat) / 25231619049680380424685904096213230025000000)
def q11EdgeS002G008082P00AtanArgument : Rat := ((1196972441825708095039 : Rat) / 86489601650000000000)
theorem q11EdgeS002G008082P00U_exact : q11EdgeS002G008082X - pinnedEdge 0 = q11EdgeS002G008082P00U := by
  have hBridge1 : q11EdgeS002G008082X = N3.frac (12028529102598681166601) (5023108504669233245000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12028529102598681166601 : Int) * 32 - (8 : Int) * 5023108504669233245000) * (5023108504669233245000 : Int) = (10772751976431372855351 : Int) * 5023108504669233245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G008082X - pinnedEdge 0) = N3.frac (10772751976431372855351) (5023108504669233245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G008082P00U = N3.frac (10772751976431372855351) (5023108504669233245000) := rfl
  have hInt9 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10772751976431372855351 : Int) * 5023108504669233245000 = (10772751976431372855351 : Int) * 5023108504669233245000 := rfl
  have hBridge12 : (q11EdgeS002G008082X - pinnedEdge 0) = q11EdgeS002G008082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G008082P00LogArgument_exact : q11EdgeS002G008082P00U ^ 2 + q11EdgeS002G008082Y ^ 2 = q11EdgeS002G008082P00LogArgument := by
  have hBridge1 : q11EdgeS002G008082P00U = N3.frac (10772751976431372855351) (5023108504669233245000) := rfl
  have hInt2 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10772751976431372855351 : Int) * (10772751976431372855351 : Int) * (25231619049680380424685904096213230025000000 : Int) = (116052185145706050135936577387485674769333201 : Int) * 5023108504669233245000 * 5023108504669233245000 := rfl
  have hBridge6 : (q11EdgeS002G008082P00U * q11EdgeS002G008082P00U) = N3.frac (116052185145706050135936577387485674769333201) (25231619049680380424685904096213230025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P00U ^ 2) = (q11EdgeS002G008082P00U * q11EdgeS002G008082P00U) := pow_two q11EdgeS002G008082P00U
  have hBridge8 : (q11EdgeS002G008082P00U ^ 2) = N3.frac (116052185145706050135936577387485674769333201) (25231619049680380424685904096213230025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((116052185145706050135936577387485674769333201 : Int) * 1009264761987215216987436163848529201 + (24236661867185212020900000000000000 : Int) * 25231619049680380424685904096213230025000000) * (25231619049680380424685904096213230025000000 : Int) = (116658101692385680436459077387485674769333201 : Int) * 25231619049680380424685904096213230025000000 * 1009264761987215216987436163848529201 := rfl
  have hBridge21 : ((q11EdgeS002G008082P00U ^ 2) + (q11EdgeS002G008082Y ^ 2)) = N3.frac (116658101692385680436459077387485674769333201) (25231619049680380424685904096213230025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G008082P00LogArgument = N3.frac (116658101692385680436459077387485674769333201) (25231619049680380424685904096213230025000000) := rfl
  have hInt23 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116658101692385680436459077387485674769333201 : Int) * 25231619049680380424685904096213230025000000 = (116658101692385680436459077387485674769333201 : Int) * 25231619049680380424685904096213230025000000 := rfl
  have hBridge26 : ((q11EdgeS002G008082P00U ^ 2) + (q11EdgeS002G008082Y ^ 2)) = q11EdgeS002G008082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G008082P00AtanArgument_exact : q11EdgeS002G008082P00U / q11EdgeS002G008082Y = q11EdgeS002G008082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G008082P00U = N3.frac (10772751976431372855351) (5023108504669233245000) := rfl
  have hBridge2 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86489601650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (155681282970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10772751976431372855351 : Int) * 1004621700933846649 * (86489601650000000000 : Int) = (1196972441825708095039 : Int) * 5023108504669233245000 * (155681282970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G008082P00U / q11EdgeS002G008082Y) = N3.frac (1196972441825708095039) (86489601650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G008082P00AtanArgument = N3.frac (1196972441825708095039) (86489601650000000000) := rfl
  have hInt10 : (86489601650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (86489601650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1196972441825708095039 : Int) * 86489601650000000000 = (1196972441825708095039 : Int) * 86489601650000000000 := rfl
  have hBridge13 : (q11EdgeS002G008082P00U / q11EdgeS002G008082Y) = q11EdgeS002G008082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G008082P00LogK : Int := 2
def q11EdgeS002G008082P00LogDown : Rat := ((79430928407 : Rat) / 68719476736)
def q11EdgeS002G008082P00LogUp : Rat := ((1270894854513 : Rat) / 1099511627776)
def q11EdgeS002G008082P00LogY : Rat := ((10711451671 : Rat) / 148150405143)
theorem q11EdgeS002G008082P00LogK_exact : logRed q11EdgeS002G008082P00LogArgument = q11EdgeS002G008082P00LogK := by
  have hBridge1 : q11EdgeS002G008082P00LogArgument = N3.frac (116658101692385680436459077387485674769333201) (25231619049680380424685904096213230025000000) := rfl
  have hInt2 : (25231619049680380424685904096213230025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11764317620575802145715724623440867109906801 : Int) * 116658101692385680436459077387485674769333201 + (-54392187779168355564654343591348307993818481 : Int) * 25231619049680380424685904096213230025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G008082P00LogArgument.num = (116658101692385680436459077387485674769333201 : Int) ∧ q11EdgeS002G008082P00LogArgument.den = (25231619049680380424685904096213230025000000 : Nat) := N3.canonical hInt2 (11764317620575802145715724623440867109906801) (-54392187779168355564654343591348307993818481) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116658101692385680436459077387485674769333201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116658101692385680436459077387485674769333201 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116658101692385680436459077387485674769333201 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25231619049680380424685904096213230025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25231619049680380424685904096213230025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25231619049680380424685904096213230025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100926476198721521698743616384852920100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116658101692385680436459077387485674769333201 : Int) * 1 * (100926476198721521698743616384852920100000000 : Int) = (116658101692385680436459077387485674769333201 : Int) * 25231619049680380424685904096213230025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G008082P00LogArgument / pow2z (2 : Int)) = N3.frac (116658101692385680436459077387485674769333201) (100926476198721521698743616384852920100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100926476198721521698743616384852920100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100926476198721521698743616384852920099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116658101692385680436459077387485674769333201 : Int) * 3 ≤ (4 : Int) * 100926476198721521698743616384852920100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53731599717729045485597233376954656092000397 rfl
  have hBridge42 : (q11EdgeS002G008082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100926476198721521698743616384852920100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100926476198721521698743616384852920099999999 rfl
  have hInt45 : (2 : Int) * 100926476198721521698743616384852920100000000 ≤ (116658101692385680436459077387485674769333201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148121352679713997911889999392751184107999603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G008082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G008082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G008082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116658101692385680436459077387485674769333201 : Int) - (Nat.log2 25231619049680380424685904096213230025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G008082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G008082P00LogDown_exact : rdn (q11EdgeS002G008082P00LogArgument / pow2z q11EdgeS002G008082P00LogK) = q11EdgeS002G008082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G008082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G008082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G008082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P00LogArgument = N3.frac (116658101692385680436459077387485674769333201) (25231619049680380424685904096213230025000000) := rfl
  have hInt10 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100926476198721521698743616384852920100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116658101692385680436459077387485674769333201 : Int) * 1 * (100926476198721521698743616384852920100000000 : Int) = (116658101692385680436459077387485674769333201 : Int) * 25231619049680380424685904096213230025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P00LogArgument / pow2z q11EdgeS002G008082P00LogK) = N3.frac (116658101692385680436459077387485674769333201) (100926476198721521698743616384852920100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100926476198721521698743616384852920100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1270894854512 : Int) * 100926476198721521698743616384852920100000000 ≤ (116658101692385680436459077387485674769333201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70100801756458877309136466503420666430590976 rfl
  have hInt18 : (116658101692385680436459077387485674769333201 : Int) * 1099511627776 < ((1270894854512 : Int)+1) * 100926476198721521698743616384852920100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30825674442262644389607149881432253669409023 rfl
  have hBridge19 : (rdn (q11EdgeS002G008082P00LogArgument / pow2z q11EdgeS002G008082P00LogK)) = N3.frac (1270894854512) 1099511627776 := root129_rdn_cert (1270894854512 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G008082P00LogDown = N3.frac (79430928407) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1270894854512 : Int) * 68719476736 = (79430928407 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G008082P00LogArgument / pow2z q11EdgeS002G008082P00LogK)) = q11EdgeS002G008082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G008082P00LogUp_exact : rup (q11EdgeS002G008082P00LogArgument / pow2z q11EdgeS002G008082P00LogK) = q11EdgeS002G008082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G008082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G008082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G008082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P00LogArgument = N3.frac (116658101692385680436459077387485674769333201) (25231619049680380424685904096213230025000000) := rfl
  have hInt10 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100926476198721521698743616384852920100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116658101692385680436459077387485674769333201 : Int) * 1 * (100926476198721521698743616384852920100000000 : Int) = (116658101692385680436459077387485674769333201 : Int) * 25231619049680380424685904096213230025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P00LogArgument / pow2z q11EdgeS002G008082P00LogK) = N3.frac (116658101692385680436459077387485674769333201) (100926476198721521698743616384852920100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100926476198721521698743616384852920100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1270894854513 : Int)-1) * 100926476198721521698743616384852920100000000 < (116658101692385680436459077387485674769333201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70100801756458877309136466503420666430590975 rfl
  have hInt18 : (116658101692385680436459077387485674769333201 : Int) * 1099511627776 ≤ (1270894854513 : Int) * 100926476198721521698743616384852920100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30825674442262644389607149881432253669409024 rfl
  have hBridge19 : (rup (q11EdgeS002G008082P00LogArgument / pow2z q11EdgeS002G008082P00LogK)) = N3.frac (1270894854513) 1099511627776 := root129_rup_cert (1270894854513 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G008082P00LogUp = N3.frac (1270894854513) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1270894854513 : Int) * 1099511627776 = (1270894854513 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G008082P00LogArgument / pow2z q11EdgeS002G008082P00LogK)) = q11EdgeS002G008082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G008082P00LogY_exact : logCoordinate q11EdgeS002G008082P00LogDown = q11EdgeS002G008082P00LogY := by
  have hBridge1 : q11EdgeS002G008082P00LogDown = N3.frac (79430928407) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((79430928407 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (10711451671 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS002G008082P00LogDown - (1 : Rat)) = N3.frac (10711451671) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((79430928407 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (148150405143 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS002G008082P00LogDown + (1 : Rat)) = N3.frac (148150405143) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10711451671 : Int) * 68719476736 * (148150405143 : Int) = (10711451671 : Int) * 68719476736 * (148150405143 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G008082P00LogDown - (1 : Rat)) / (q11EdgeS002G008082P00LogDown + (1 : Rat))) = N3.frac (10711451671) (148150405143) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G008082P00LogDown = ((q11EdgeS002G008082P00LogDown - (1 : Rat)) / (q11EdgeS002G008082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G008082P00LogDown = N3.frac (10711451671) (148150405143) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G008082P00LogY = N3.frac (10711451671) (148150405143) := rfl
  have hInt23 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10711451671 : Int) * 148150405143 = (10711451671 : Int) * 148150405143 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G008082P00LogDown = q11EdgeS002G008082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G008082P00LogH0 : Rat := ((1964480113329265830751665342397610938496388122608510776859466840186138079411051780174767935934766805574471868191948 : Rat) / 1961052246021723941516337762262417061361945361078409676512229154418841574042057784331904780733877407907760469990865)
def q11EdgeS002G008082P00LogH1 : Rat := ((29876336121377670544917116780075838915075517098664265678129308846923174201628334388226853963 : Rat) / 89347720564465427103672168427861256065793246565906782755841787251485184076734275994281832385)
def q11EdgeS002G008082P00LogH2 : Rat := ((817208689420543339198101058107769505796103030913616294199500806231648 : Rat) / 4070781482880168385294494932441479284130938891733057341322235331506865)
def q11EdgeS002G008082P00LogH3 : Rat := ((5320761068925614548989994425277867523639320855 : Rat) / 37093866025163346100988198517659838567129623277)
def q11EdgeS002G008082P00LogH4 : Rat := ((26940731639609663065012 : Rat) / 241433967984385449354939)
def q11EdgeS002G008082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G008082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G008082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G008082P00LogP1 : Rat := ((114735196900168692241 : Rat) / 21948542544035040850449)
def q11EdgeS002G008082P00LogP2 : Rat := ((13164165407720479484973302962872173602081 : Rat) / 481738519807316183129716863865712189183501601)
def q11EdgeS002G008082P00LogP3 : Rat := ((1510393110081198686434345553074406900067724631510376086153521 : Rat) / 10573458397091346455310376447899946192547893225280668419018793068849)
def q11EdgeS002G008082P00LogP4 : Rat := ((173295250881824497874596553053012342080705515071041232157735980120010946527530561 : Rat) / 232072001466143966503044593319120145625437004067290344820368278575286192407102015569563201)
def q11EdgeS002G008082P00LogP5 : Rat := ((19883064731790265959111379223313832636265291006378086075834842756940031327964366282616721198531077201 : Rat) / 5093642197459023224717760421460823536005052885917947211720075725763224867641708530732220209698382877682494727249)
def q11EdgeS002G008082P00LogP6 : Rat := ((2281287346980755973069565208124110170945325894126299391566442080231476811476710873807075068862226587468888290221180697441 : Rat) / 111798022475021505498883714363455208772446038993177575294668044132146777591630232934594857672081793247649160098894367138898763254184801)
theorem q11EdgeS002G008082P00LogH6_exact : hsum (q11EdgeS002G008082P00LogY ^ 2) 6 0 = q11EdgeS002G008082P00LogH6 := by
  have hBridge1 : q11EdgeS002G008082P00LogY = N3.frac (10711451671) (148150405143) := rfl
  have hInt2 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10711451671 : Int) * (10711451671 : Int) * (21948542544035040850449 : Int) = (114735196900168692241 : Int) * 148150405143 * 148150405143 := rfl
  have hBridge6 : (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogY) = N3.frac (114735196900168692241) (21948542544035040850449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P00LogY ^ 2) = (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogY) := pow_two q11EdgeS002G008082P00LogY
  have hBridge8 : (q11EdgeS002G008082P00LogY ^ 2) = N3.frac (114735196900168692241) (21948542544035040850449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G008082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G008082P00LogH5_exact : hsum (q11EdgeS002G008082P00LogY ^ 2) 5 1 = q11EdgeS002G008082P00LogH5 := by
  have hBridge1 : q11EdgeS002G008082P00LogY = N3.frac (10711451671) (148150405143) := rfl
  have hInt2 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10711451671 : Int) * (10711451671 : Int) * (21948542544035040850449 : Int) = (114735196900168692241 : Int) * 148150405143 * 148150405143 := rfl
  have hBridge6 : (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogY) = N3.frac (114735196900168692241) (21948542544035040850449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P00LogY ^ 2) = (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogY) := pow_two q11EdgeS002G008082P00LogY
  have hBridge8 : (q11EdgeS002G008082P00LogY ^ 2) = N3.frac (114735196900168692241) (21948542544035040850449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114735196900168692241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 21948542544035040850449 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G008082P00LogY ^ 2) * q11EdgeS002G008082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G008082P00LogY ^ 2) * q11EdgeS002G008082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G008082P00LogY ^ 2) * q11EdgeS002G008082P00LogH6)) = q11EdgeS002G008082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P00LogY ^ 2) 5 0 q11EdgeS002G008082P00LogH6 q11EdgeS002G008082P00LogH5 q11EdgeS002G008082P00LogH6_exact hBridge32
theorem q11EdgeS002G008082P00LogH4_exact : hsum (q11EdgeS002G008082P00LogY ^ 2) 4 2 = q11EdgeS002G008082P00LogH4 := by
  have hBridge1 : q11EdgeS002G008082P00LogY = N3.frac (10711451671) (148150405143) := rfl
  have hInt2 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10711451671 : Int) * (10711451671 : Int) * (21948542544035040850449 : Int) = (114735196900168692241 : Int) * 148150405143 * 148150405143 := rfl
  have hBridge6 : (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogY) = N3.frac (114735196900168692241) (21948542544035040850449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P00LogY ^ 2) = (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogY) := pow_two q11EdgeS002G008082P00LogY
  have hBridge8 : (q11EdgeS002G008082P00LogY ^ 2) = N3.frac (114735196900168692241) (21948542544035040850449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P00LogH4 = N3.frac (26940731639609663065012) (241433967984385449354939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (241433967984385449354939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114735196900168692241 : Int) * (1 : Int) * (241433967984385449354939 : Int) = (114735196900168692241 : Int) * 21948542544035040850449 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G008082P00LogY ^ 2) * q11EdgeS002G008082P00LogH5) = N3.frac (114735196900168692241) (241433967984385449354939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (241433967984385449354939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (241433967984385449354939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 241433967984385449354939 + (114735196900168692241 : Int) * 9) * (241433967984385449354939 : Int) = (26940731639609663065012 : Int) * 9 * 241433967984385449354939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G008082P00LogY ^ 2) * q11EdgeS002G008082P00LogH5)) = N3.frac (26940731639609663065012) (241433967984385449354939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (241433967984385449354939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (241433967984385449354939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26940731639609663065012 : Int) * 241433967984385449354939 = (26940731639609663065012 : Int) * 241433967984385449354939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G008082P00LogY ^ 2) * q11EdgeS002G008082P00LogH5)) = q11EdgeS002G008082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P00LogY ^ 2) 4 1 q11EdgeS002G008082P00LogH5 q11EdgeS002G008082P00LogH4 q11EdgeS002G008082P00LogH5_exact hBridge32
theorem q11EdgeS002G008082P00LogH3_exact : hsum (q11EdgeS002G008082P00LogY ^ 2) 3 3 = q11EdgeS002G008082P00LogH3 := by
  have hBridge1 : q11EdgeS002G008082P00LogY = N3.frac (10711451671) (148150405143) := rfl
  have hInt2 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10711451671 : Int) * (10711451671 : Int) * (21948542544035040850449 : Int) = (114735196900168692241 : Int) * 148150405143 * 148150405143 := rfl
  have hBridge6 : (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogY) = N3.frac (114735196900168692241) (21948542544035040850449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P00LogY ^ 2) = (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogY) := pow_two q11EdgeS002G008082P00LogY
  have hBridge8 : (q11EdgeS002G008082P00LogY ^ 2) = N3.frac (114735196900168692241) (21948542544035040850449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P00LogH3 = N3.frac (5320761068925614548989994425277867523639320855) (37093866025163346100988198517659838567129623277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P00LogH4 = N3.frac (26940731639609663065012) (241433967984385449354939) := rfl
  have hInt19 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (241433967984385449354939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5299123717880478014426885502522834081018517611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114735196900168692241 : Int) * (26940731639609663065012 : Int) * (5299123717880478014426885502522834081018517611 : Int) = (3091050149305219223301274679290491802971892 : Int) * 21948542544035040850449 * 241433967984385449354939 := rfl
  have hBridge23 : ((q11EdgeS002G008082P00LogY ^ 2) * q11EdgeS002G008082P00LogH4) = N3.frac (3091050149305219223301274679290491802971892) (5299123717880478014426885502522834081018517611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5299123717880478014426885502522834081018517611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37093866025163346100988198517659838567129623277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5299123717880478014426885502522834081018517611 + (3091050149305219223301274679290491802971892 : Int) * 7) * (37093866025163346100988198517659838567129623277 : Int) = (5320761068925614548989994425277867523639320855 : Int) * 7 * 5299123717880478014426885502522834081018517611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G008082P00LogY ^ 2) * q11EdgeS002G008082P00LogH4)) = N3.frac (5320761068925614548989994425277867523639320855) (37093866025163346100988198517659838567129623277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37093866025163346100988198517659838567129623277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37093866025163346100988198517659838567129623277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5320761068925614548989994425277867523639320855 : Int) * 37093866025163346100988198517659838567129623277 = (5320761068925614548989994425277867523639320855 : Int) * 37093866025163346100988198517659838567129623277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G008082P00LogY ^ 2) * q11EdgeS002G008082P00LogH4)) = q11EdgeS002G008082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P00LogY ^ 2) 3 2 q11EdgeS002G008082P00LogH4 q11EdgeS002G008082P00LogH3 q11EdgeS002G008082P00LogH4_exact hBridge32
theorem q11EdgeS002G008082P00LogH2_exact : hsum (q11EdgeS002G008082P00LogY ^ 2) 2 4 = q11EdgeS002G008082P00LogH2 := by
  have hBridge1 : q11EdgeS002G008082P00LogY = N3.frac (10711451671) (148150405143) := rfl
  have hInt2 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10711451671 : Int) * (10711451671 : Int) * (21948542544035040850449 : Int) = (114735196900168692241 : Int) * 148150405143 * 148150405143 := rfl
  have hBridge6 : (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogY) = N3.frac (114735196900168692241) (21948542544035040850449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P00LogY ^ 2) = (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogY) := pow_two q11EdgeS002G008082P00LogY
  have hBridge8 : (q11EdgeS002G008082P00LogY ^ 2) = N3.frac (114735196900168692241) (21948542544035040850449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P00LogH2 = N3.frac (817208689420543339198101058107769505796103030913616294199500806231648) (4070781482880168385294494932441479284130938891733057341322235331506865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P00LogH3 = N3.frac (5320761068925614548989994425277867523639320855) (37093866025163346100988198517659838567129623277) := rfl
  have hInt19 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37093866025163346100988198517659838567129623277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (814156296576033677058898986488295856826187778346611468264447066301373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114735196900168692241 : Int) * (5320761068925614548989994425277867523639320855 : Int) * (814156296576033677058898986488295856826187778346611468264447066301373 : Int) = (610478568901932427840414323894729793983050513400965187010747986055 : Int) * 21948542544035040850449 * 37093866025163346100988198517659838567129623277 := rfl
  have hBridge23 : ((q11EdgeS002G008082P00LogY ^ 2) * q11EdgeS002G008082P00LogH3) = N3.frac (610478568901932427840414323894729793983050513400965187010747986055) (814156296576033677058898986488295856826187778346611468264447066301373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (814156296576033677058898986488295856826187778346611468264447066301373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4070781482880168385294494932441479284130938891733057341322235331506865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 814156296576033677058898986488295856826187778346611468264447066301373 + (610478568901932427840414323894729793983050513400965187010747986055 : Int) * 5) * (4070781482880168385294494932441479284130938891733057341322235331506865 : Int) = (817208689420543339198101058107769505796103030913616294199500806231648 : Int) * 5 * 814156296576033677058898986488295856826187778346611468264447066301373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G008082P00LogY ^ 2) * q11EdgeS002G008082P00LogH3)) = N3.frac (817208689420543339198101058107769505796103030913616294199500806231648) (4070781482880168385294494932441479284130938891733057341322235331506865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4070781482880168385294494932441479284130938891733057341322235331506865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4070781482880168385294494932441479284130938891733057341322235331506865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (817208689420543339198101058107769505796103030913616294199500806231648 : Int) * 4070781482880168385294494932441479284130938891733057341322235331506865 = (817208689420543339198101058107769505796103030913616294199500806231648 : Int) * 4070781482880168385294494932441479284130938891733057341322235331506865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G008082P00LogY ^ 2) * q11EdgeS002G008082P00LogH3)) = q11EdgeS002G008082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P00LogY ^ 2) 2 3 q11EdgeS002G008082P00LogH3 q11EdgeS002G008082P00LogH2 q11EdgeS002G008082P00LogH3_exact hBridge32
theorem q11EdgeS002G008082P00LogH1_exact : hsum (q11EdgeS002G008082P00LogY ^ 2) 1 5 = q11EdgeS002G008082P00LogH1 := by
  have hBridge1 : q11EdgeS002G008082P00LogY = N3.frac (10711451671) (148150405143) := rfl
  have hInt2 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10711451671 : Int) * (10711451671 : Int) * (21948542544035040850449 : Int) = (114735196900168692241 : Int) * 148150405143 * 148150405143 := rfl
  have hBridge6 : (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogY) = N3.frac (114735196900168692241) (21948542544035040850449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P00LogY ^ 2) = (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogY) := pow_two q11EdgeS002G008082P00LogY
  have hBridge8 : (q11EdgeS002G008082P00LogY ^ 2) = N3.frac (114735196900168692241) (21948542544035040850449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P00LogH1 = N3.frac (29876336121377670544917116780075838915075517098664265678129308846923174201628334388226853963) (89347720564465427103672168427861256065793246565906782755841787251485184076734275994281832385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P00LogH2 = N3.frac (817208689420543339198101058107769505796103030913616294199500806231648) (4070781482880168385294494932441479284130938891733057341322235331506865) := rfl
  have hInt19 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4070781482880168385294494932441479284130938891733057341322235331506865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (89347720564465427103672168427861256065793246565906782755841787251485184076734275994281832385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114735196900168692241 : Int) * (817208689420543339198101058107769505796103030913616294199500806231648 : Int) * (89347720564465427103672168427861256065793246565906782755841787251485184076734275994281832385 : Int) = (93762599889194843693060637455420226477768243362004759515379763094779509383575723466243168 : Int) * 21948542544035040850449 * 4070781482880168385294494932441479284130938891733057341322235331506865 := rfl
  have hBridge23 : ((q11EdgeS002G008082P00LogY ^ 2) * q11EdgeS002G008082P00LogH2) = N3.frac (93762599889194843693060637455420226477768243362004759515379763094779509383575723466243168) (89347720564465427103672168427861256065793246565906782755841787251485184076734275994281832385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89347720564465427103672168427861256065793246565906782755841787251485184076734275994281832385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (89347720564465427103672168427861256065793246565906782755841787251485184076734275994281832385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 89347720564465427103672168427861256065793246565906782755841787251485184076734275994281832385 + (93762599889194843693060637455420226477768243362004759515379763094779509383575723466243168 : Int) * 3) * (89347720564465427103672168427861256065793246565906782755841787251485184076734275994281832385 : Int) = (29876336121377670544917116780075838915075517098664265678129308846923174201628334388226853963 : Int) * 3 * 89347720564465427103672168427861256065793246565906782755841787251485184076734275994281832385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G008082P00LogY ^ 2) * q11EdgeS002G008082P00LogH2)) = N3.frac (29876336121377670544917116780075838915075517098664265678129308846923174201628334388226853963) (89347720564465427103672168427861256065793246565906782755841787251485184076734275994281832385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89347720564465427103672168427861256065793246565906782755841787251485184076734275994281832385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89347720564465427103672168427861256065793246565906782755841787251485184076734275994281832385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29876336121377670544917116780075838915075517098664265678129308846923174201628334388226853963 : Int) * 89347720564465427103672168427861256065793246565906782755841787251485184076734275994281832385 = (29876336121377670544917116780075838915075517098664265678129308846923174201628334388226853963 : Int) * 89347720564465427103672168427861256065793246565906782755841787251485184076734275994281832385 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G008082P00LogY ^ 2) * q11EdgeS002G008082P00LogH2)) = q11EdgeS002G008082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P00LogY ^ 2) 1 4 q11EdgeS002G008082P00LogH2 q11EdgeS002G008082P00LogH1 q11EdgeS002G008082P00LogH2_exact hBridge32
theorem q11EdgeS002G008082P00LogH0_exact : hsum (q11EdgeS002G008082P00LogY ^ 2) 0 6 = q11EdgeS002G008082P00LogH0 := by
  have hBridge1 : q11EdgeS002G008082P00LogY = N3.frac (10711451671) (148150405143) := rfl
  have hInt2 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10711451671 : Int) * (10711451671 : Int) * (21948542544035040850449 : Int) = (114735196900168692241 : Int) * 148150405143 * 148150405143 := rfl
  have hBridge6 : (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogY) = N3.frac (114735196900168692241) (21948542544035040850449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P00LogY ^ 2) = (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogY) := pow_two q11EdgeS002G008082P00LogY
  have hBridge8 : (q11EdgeS002G008082P00LogY ^ 2) = N3.frac (114735196900168692241) (21948542544035040850449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P00LogH0 = N3.frac (1964480113329265830751665342397610938496388122608510776859466840186138079411051780174767935934766805574471868191948) (1961052246021723941516337762262417061361945361078409676512229154418841574042057784331904780733877407907760469990865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P00LogH1 = N3.frac (29876336121377670544917116780075838915075517098664265678129308846923174201628334388226853963) (89347720564465427103672168427861256065793246565906782755841787251485184076734275994281832385) := rfl
  have hInt19 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89347720564465427103672168427861256065793246565906782755841787251485184076734275994281832385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1961052246021723941516337762262417061361945361078409676512229154418841574042057784331904780733877407907760469990865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114735196900168692241 : Int) * (29876336121377670544917116780075838915075517098664265678129308846923174201628334388226853963 : Int) * (1961052246021723941516337762262417061361945361078409676512229154418841574042057784331904780733877407907760469990865 : Int) = (3427867307541889235327580135193877134442761530101100347237685767296505368993995842863155200889397666711398201083 : Int) * 21948542544035040850449 * 89347720564465427103672168427861256065793246565906782755841787251485184076734275994281832385 := rfl
  have hBridge23 : ((q11EdgeS002G008082P00LogY ^ 2) * q11EdgeS002G008082P00LogH1) = N3.frac (3427867307541889235327580135193877134442761530101100347237685767296505368993995842863155200889397666711398201083) (1961052246021723941516337762262417061361945361078409676512229154418841574042057784331904780733877407907760469990865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1961052246021723941516337762262417061361945361078409676512229154418841574042057784331904780733877407907760469990865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1961052246021723941516337762262417061361945361078409676512229154418841574042057784331904780733877407907760469990865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1961052246021723941516337762262417061361945361078409676512229154418841574042057784331904780733877407907760469990865 + (3427867307541889235327580135193877134442761530101100347237685767296505368993995842863155200889397666711398201083 : Int) * 1) * (1961052246021723941516337762262417061361945361078409676512229154418841574042057784331904780733877407907760469990865 : Int) = (1964480113329265830751665342397610938496388122608510776859466840186138079411051780174767935934766805574471868191948 : Int) * 1 * 1961052246021723941516337762262417061361945361078409676512229154418841574042057784331904780733877407907760469990865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G008082P00LogY ^ 2) * q11EdgeS002G008082P00LogH1)) = N3.frac (1964480113329265830751665342397610938496388122608510776859466840186138079411051780174767935934766805574471868191948) (1961052246021723941516337762262417061361945361078409676512229154418841574042057784331904780733877407907760469990865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1961052246021723941516337762262417061361945361078409676512229154418841574042057784331904780733877407907760469990865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1961052246021723941516337762262417061361945361078409676512229154418841574042057784331904780733877407907760469990865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1964480113329265830751665342397610938496388122608510776859466840186138079411051780174767935934766805574471868191948 : Int) * 1961052246021723941516337762262417061361945361078409676512229154418841574042057784331904780733877407907760469990865 = (1964480113329265830751665342397610938496388122608510776859466840186138079411051780174767935934766805574471868191948 : Int) * 1961052246021723941516337762262417061361945361078409676512229154418841574042057784331904780733877407907760469990865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G008082P00LogY ^ 2) * q11EdgeS002G008082P00LogH1)) = q11EdgeS002G008082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P00LogY ^ 2) 0 5 q11EdgeS002G008082P00LogH1 q11EdgeS002G008082P00LogH0 q11EdgeS002G008082P00LogH1_exact hBridge32
theorem q11EdgeS002G008082P00LogP0_exact : (q11EdgeS002G008082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G008082P00LogP0 := by
  have hBridge1 : q11EdgeS002G008082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G008082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G008082P00LogP1_exact : (q11EdgeS002G008082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G008082P00LogP1 := by
  have hBridge1 : q11EdgeS002G008082P00LogP1 = N3.frac (114735196900168692241) (21948542544035040850449) := rfl
  have hBridge2 : q11EdgeS002G008082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G008082P00LogY = N3.frac (10711451671) (148150405143) := rfl
  have hInt4 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10711451671 : Int) * (10711451671 : Int) * (21948542544035040850449 : Int) = (114735196900168692241 : Int) * 148150405143 * 148150405143 := rfl
  have hBridge8 : (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogY) = N3.frac (114735196900168692241) (21948542544035040850449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P00LogY ^ 2) = (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogY) := pow_two q11EdgeS002G008082P00LogY
  have hBridge10 : (q11EdgeS002G008082P00LogY ^ 2) = N3.frac (114735196900168692241) (21948542544035040850449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (114735196900168692241 : Int) * (21948542544035040850449 : Int) = (114735196900168692241 : Int) * 1 * 21948542544035040850449 := rfl
  have hBridge15 : (q11EdgeS002G008082P00LogP0 * (q11EdgeS002G008082P00LogY ^ 2)) = N3.frac (114735196900168692241) (21948542544035040850449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (114735196900168692241 : Int) * 21948542544035040850449 = (114735196900168692241 : Int) * 21948542544035040850449 := rfl
  have hBridge19 : (q11EdgeS002G008082P00LogP0 * (q11EdgeS002G008082P00LogY ^ 2)) = q11EdgeS002G008082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P00LogY ^ 2) 0 q11EdgeS002G008082P00LogP0 q11EdgeS002G008082P00LogP1 q11EdgeS002G008082P00LogP0_exact hBridge19
theorem q11EdgeS002G008082P00LogP2_exact : (q11EdgeS002G008082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G008082P00LogP2 := by
  have hBridge1 : q11EdgeS002G008082P00LogP2 = N3.frac (13164165407720479484973302962872173602081) (481738519807316183129716863865712189183501601) := rfl
  have hBridge2 : q11EdgeS002G008082P00LogP1 = N3.frac (114735196900168692241) (21948542544035040850449) := rfl
  have hBridge3 : q11EdgeS002G008082P00LogY = N3.frac (10711451671) (148150405143) := rfl
  have hInt4 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10711451671 : Int) * (10711451671 : Int) * (21948542544035040850449 : Int) = (114735196900168692241 : Int) * 148150405143 * 148150405143 := rfl
  have hBridge8 : (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogY) = N3.frac (114735196900168692241) (21948542544035040850449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P00LogY ^ 2) = (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogY) := pow_two q11EdgeS002G008082P00LogY
  have hBridge10 : (q11EdgeS002G008082P00LogY ^ 2) = N3.frac (114735196900168692241) (21948542544035040850449) := hBridge9.trans hBridge8
  have hInt11 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (481738519807316183129716863865712189183501601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (114735196900168692241 : Int) * (114735196900168692241 : Int) * (481738519807316183129716863865712189183501601 : Int) = (13164165407720479484973302962872173602081 : Int) * 21948542544035040850449 * 21948542544035040850449 := rfl
  have hBridge15 : (q11EdgeS002G008082P00LogP1 * (q11EdgeS002G008082P00LogY ^ 2)) = N3.frac (13164165407720479484973302962872173602081) (481738519807316183129716863865712189183501601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (481738519807316183129716863865712189183501601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (481738519807316183129716863865712189183501601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13164165407720479484973302962872173602081 : Int) * 481738519807316183129716863865712189183501601 = (13164165407720479484973302962872173602081 : Int) * 481738519807316183129716863865712189183501601 := rfl
  have hBridge19 : (q11EdgeS002G008082P00LogP1 * (q11EdgeS002G008082P00LogY ^ 2)) = q11EdgeS002G008082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P00LogY ^ 2) 1 q11EdgeS002G008082P00LogP1 q11EdgeS002G008082P00LogP2 q11EdgeS002G008082P00LogP1_exact hBridge19
theorem q11EdgeS002G008082P00LogP3_exact : (q11EdgeS002G008082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G008082P00LogP3 := by
  have hBridge1 : q11EdgeS002G008082P00LogP3 = N3.frac (1510393110081198686434345553074406900067724631510376086153521) (10573458397091346455310376447899946192547893225280668419018793068849) := rfl
  have hBridge2 : q11EdgeS002G008082P00LogP2 = N3.frac (13164165407720479484973302962872173602081) (481738519807316183129716863865712189183501601) := rfl
  have hBridge3 : q11EdgeS002G008082P00LogY = N3.frac (10711451671) (148150405143) := rfl
  have hInt4 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10711451671 : Int) * (10711451671 : Int) * (21948542544035040850449 : Int) = (114735196900168692241 : Int) * 148150405143 * 148150405143 := rfl
  have hBridge8 : (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogY) = N3.frac (114735196900168692241) (21948542544035040850449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P00LogY ^ 2) = (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogY) := pow_two q11EdgeS002G008082P00LogY
  have hBridge10 : (q11EdgeS002G008082P00LogY ^ 2) = N3.frac (114735196900168692241) (21948542544035040850449) := hBridge9.trans hBridge8
  have hInt11 : (481738519807316183129716863865712189183501601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10573458397091346455310376447899946192547893225280668419018793068849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13164165407720479484973302962872173602081 : Int) * (114735196900168692241 : Int) * (10573458397091346455310376447899946192547893225280668419018793068849 : Int) = (1510393110081198686434345553074406900067724631510376086153521 : Int) * 481738519807316183129716863865712189183501601 * 21948542544035040850449 := rfl
  have hBridge15 : (q11EdgeS002G008082P00LogP2 * (q11EdgeS002G008082P00LogY ^ 2)) = N3.frac (1510393110081198686434345553074406900067724631510376086153521) (10573458397091346455310376447899946192547893225280668419018793068849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10573458397091346455310376447899946192547893225280668419018793068849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10573458397091346455310376447899946192547893225280668419018793068849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1510393110081198686434345553074406900067724631510376086153521 : Int) * 10573458397091346455310376447899946192547893225280668419018793068849 = (1510393110081198686434345553074406900067724631510376086153521 : Int) * 10573458397091346455310376447899946192547893225280668419018793068849 := rfl
  have hBridge19 : (q11EdgeS002G008082P00LogP2 * (q11EdgeS002G008082P00LogY ^ 2)) = q11EdgeS002G008082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P00LogY ^ 2) 2 q11EdgeS002G008082P00LogP2 q11EdgeS002G008082P00LogP3 q11EdgeS002G008082P00LogP2_exact hBridge19
theorem q11EdgeS002G008082P00LogP4_exact : (q11EdgeS002G008082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G008082P00LogP4 := by
  have hBridge1 : q11EdgeS002G008082P00LogP4 = N3.frac (173295250881824497874596553053012342080705515071041232157735980120010946527530561) (232072001466143966503044593319120145625437004067290344820368278575286192407102015569563201) := rfl
  have hBridge2 : q11EdgeS002G008082P00LogP3 = N3.frac (1510393110081198686434345553074406900067724631510376086153521) (10573458397091346455310376447899946192547893225280668419018793068849) := rfl
  have hBridge3 : q11EdgeS002G008082P00LogY = N3.frac (10711451671) (148150405143) := rfl
  have hInt4 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10711451671 : Int) * (10711451671 : Int) * (21948542544035040850449 : Int) = (114735196900168692241 : Int) * 148150405143 * 148150405143 := rfl
  have hBridge8 : (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogY) = N3.frac (114735196900168692241) (21948542544035040850449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P00LogY ^ 2) = (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogY) := pow_two q11EdgeS002G008082P00LogY
  have hBridge10 : (q11EdgeS002G008082P00LogY ^ 2) = N3.frac (114735196900168692241) (21948542544035040850449) := hBridge9.trans hBridge8
  have hInt11 : (10573458397091346455310376447899946192547893225280668419018793068849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (232072001466143966503044593319120145625437004067290344820368278575286192407102015569563201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1510393110081198686434345553074406900067724631510376086153521 : Int) * (114735196900168692241 : Int) * (232072001466143966503044593319120145625437004067290344820368278575286192407102015569563201 : Int) = (173295250881824497874596553053012342080705515071041232157735980120010946527530561 : Int) * 10573458397091346455310376447899946192547893225280668419018793068849 * 21948542544035040850449 := rfl
  have hBridge15 : (q11EdgeS002G008082P00LogP3 * (q11EdgeS002G008082P00LogY ^ 2)) = N3.frac (173295250881824497874596553053012342080705515071041232157735980120010946527530561) (232072001466143966503044593319120145625437004067290344820368278575286192407102015569563201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (232072001466143966503044593319120145625437004067290344820368278575286192407102015569563201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (232072001466143966503044593319120145625437004067290344820368278575286192407102015569563201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (173295250881824497874596553053012342080705515071041232157735980120010946527530561 : Int) * 232072001466143966503044593319120145625437004067290344820368278575286192407102015569563201 = (173295250881824497874596553053012342080705515071041232157735980120010946527530561 : Int) * 232072001466143966503044593319120145625437004067290344820368278575286192407102015569563201 := rfl
  have hBridge19 : (q11EdgeS002G008082P00LogP3 * (q11EdgeS002G008082P00LogY ^ 2)) = q11EdgeS002G008082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P00LogY ^ 2) 3 q11EdgeS002G008082P00LogP3 q11EdgeS002G008082P00LogP4 q11EdgeS002G008082P00LogP3_exact hBridge19
theorem q11EdgeS002G008082P00LogP5_exact : (q11EdgeS002G008082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G008082P00LogP5 := by
  have hBridge1 : q11EdgeS002G008082P00LogP5 = N3.frac (19883064731790265959111379223313832636265291006378086075834842756940031327964366282616721198531077201) (5093642197459023224717760421460823536005052885917947211720075725763224867641708530732220209698382877682494727249) := rfl
  have hBridge2 : q11EdgeS002G008082P00LogP4 = N3.frac (173295250881824497874596553053012342080705515071041232157735980120010946527530561) (232072001466143966503044593319120145625437004067290344820368278575286192407102015569563201) := rfl
  have hBridge3 : q11EdgeS002G008082P00LogY = N3.frac (10711451671) (148150405143) := rfl
  have hInt4 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10711451671 : Int) * (10711451671 : Int) * (21948542544035040850449 : Int) = (114735196900168692241 : Int) * 148150405143 * 148150405143 := rfl
  have hBridge8 : (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogY) = N3.frac (114735196900168692241) (21948542544035040850449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P00LogY ^ 2) = (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogY) := pow_two q11EdgeS002G008082P00LogY
  have hBridge10 : (q11EdgeS002G008082P00LogY ^ 2) = N3.frac (114735196900168692241) (21948542544035040850449) := hBridge9.trans hBridge8
  have hInt11 : (232072001466143966503044593319120145625437004067290344820368278575286192407102015569563201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5093642197459023224717760421460823536005052885917947211720075725763224867641708530732220209698382877682494727249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (173295250881824497874596553053012342080705515071041232157735980120010946527530561 : Int) * (114735196900168692241 : Int) * (5093642197459023224717760421460823536005052885917947211720075725763224867641708530732220209698382877682494727249 : Int) = (19883064731790265959111379223313832636265291006378086075834842756940031327964366282616721198531077201 : Int) * 232072001466143966503044593319120145625437004067290344820368278575286192407102015569563201 * 21948542544035040850449 := rfl
  have hBridge15 : (q11EdgeS002G008082P00LogP4 * (q11EdgeS002G008082P00LogY ^ 2)) = N3.frac (19883064731790265959111379223313832636265291006378086075834842756940031327964366282616721198531077201) (5093642197459023224717760421460823536005052885917947211720075725763224867641708530732220209698382877682494727249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5093642197459023224717760421460823536005052885917947211720075725763224867641708530732220209698382877682494727249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5093642197459023224717760421460823536005052885917947211720075725763224867641708530732220209698382877682494727249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19883064731790265959111379223313832636265291006378086075834842756940031327964366282616721198531077201 : Int) * 5093642197459023224717760421460823536005052885917947211720075725763224867641708530732220209698382877682494727249 = (19883064731790265959111379223313832636265291006378086075834842756940031327964366282616721198531077201 : Int) * 5093642197459023224717760421460823536005052885917947211720075725763224867641708530732220209698382877682494727249 := rfl
  have hBridge19 : (q11EdgeS002G008082P00LogP4 * (q11EdgeS002G008082P00LogY ^ 2)) = q11EdgeS002G008082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P00LogY ^ 2) 4 q11EdgeS002G008082P00LogP4 q11EdgeS002G008082P00LogP5 q11EdgeS002G008082P00LogP4_exact hBridge19
theorem q11EdgeS002G008082P00LogP6_exact : (q11EdgeS002G008082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G008082P00LogP6 := by
  have hBridge1 : q11EdgeS002G008082P00LogP6 = N3.frac (2281287346980755973069565208124110170945325894126299391566442080231476811476710873807075068862226587468888290221180697441) (111798022475021505498883714363455208772446038993177575294668044132146777591630232934594857672081793247649160098894367138898763254184801) := rfl
  have hBridge2 : q11EdgeS002G008082P00LogP5 = N3.frac (19883064731790265959111379223313832636265291006378086075834842756940031327964366282616721198531077201) (5093642197459023224717760421460823536005052885917947211720075725763224867641708530732220209698382877682494727249) := rfl
  have hBridge3 : q11EdgeS002G008082P00LogY = N3.frac (10711451671) (148150405143) := rfl
  have hInt4 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10711451671 : Int) * (10711451671 : Int) * (21948542544035040850449 : Int) = (114735196900168692241 : Int) * 148150405143 * 148150405143 := rfl
  have hBridge8 : (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogY) = N3.frac (114735196900168692241) (21948542544035040850449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P00LogY ^ 2) = (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogY) := pow_two q11EdgeS002G008082P00LogY
  have hBridge10 : (q11EdgeS002G008082P00LogY ^ 2) = N3.frac (114735196900168692241) (21948542544035040850449) := hBridge9.trans hBridge8
  have hInt11 : (5093642197459023224717760421460823536005052885917947211720075725763224867641708530732220209698382877682494727249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (111798022475021505498883714363455208772446038993177575294668044132146777591630232934594857672081793247649160098894367138898763254184801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19883064731790265959111379223313832636265291006378086075834842756940031327964366282616721198531077201 : Int) * (114735196900168692241 : Int) * (111798022475021505498883714363455208772446038993177575294668044132146777591630232934594857672081793247649160098894367138898763254184801 : Int) = (2281287346980755973069565208124110170945325894126299391566442080231476811476710873807075068862226587468888290221180697441 : Int) * 5093642197459023224717760421460823536005052885917947211720075725763224867641708530732220209698382877682494727249 * 21948542544035040850449 := rfl
  have hBridge15 : (q11EdgeS002G008082P00LogP5 * (q11EdgeS002G008082P00LogY ^ 2)) = N3.frac (2281287346980755973069565208124110170945325894126299391566442080231476811476710873807075068862226587468888290221180697441) (111798022475021505498883714363455208772446038993177575294668044132146777591630232934594857672081793247649160098894367138898763254184801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (111798022475021505498883714363455208772446038993177575294668044132146777591630232934594857672081793247649160098894367138898763254184801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (111798022475021505498883714363455208772446038993177575294668044132146777591630232934594857672081793247649160098894367138898763254184801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2281287346980755973069565208124110170945325894126299391566442080231476811476710873807075068862226587468888290221180697441 : Int) * 111798022475021505498883714363455208772446038993177575294668044132146777591630232934594857672081793247649160098894367138898763254184801 = (2281287346980755973069565208124110170945325894126299391566442080231476811476710873807075068862226587468888290221180697441 : Int) * 111798022475021505498883714363455208772446038993177575294668044132146777591630232934594857672081793247649160098894367138898763254184801 := rfl
  have hBridge19 : (q11EdgeS002G008082P00LogP5 * (q11EdgeS002G008082P00LogY ^ 2)) = q11EdgeS002G008082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P00LogY ^ 2) 5 q11EdgeS002G008082P00LogP5 q11EdgeS002G008082P00LogP6 q11EdgeS002G008082P00LogP5_exact hBridge19
def q11EdgeS002G008082P00LogPositive : QI := ⟨((841758348821 : Rat) / 549755813888), ((420879174411 : Rat) / 274877906944)⟩
theorem q11EdgeS002G008082P00LogPositive_exact : logPos q11EdgeS002G008082P00LogArgument q11EdgeS002G008082P00LogK = q11EdgeS002G008082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G008082P00LogArgument q11EdgeS002G008082P00LogK q11EdgeS002G008082P00LogDown q11EdgeS002G008082P00LogUp q11EdgeS002G008082P00LogY q11EdgeS002G008082P00LogH0 q11EdgeS002G008082P00LogP6 q11EdgeS002G008082P00LogPositive
    q11EdgeS002G008082P00LogDown_exact q11EdgeS002G008082P00LogUp_exact q11EdgeS002G008082P00LogY_exact q11EdgeS002G008082P00LogH0_exact q11EdgeS002G008082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P00LogDown = N3.frac (79430928407) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G008082P00LogUp = N3.frac (1270894854513) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G008082P00LogY = N3.frac (10711451671) (148150405143) := rfl
  have hBridge7 : q11EdgeS002G008082P00LogH0 = N3.frac (1964480113329265830751665342397610938496388122608510776859466840186138079411051780174767935934766805574471868191948) (1961052246021723941516337762262417061361945361078409676512229154418841574042057784331904780733877407907760469990865) := rfl
  have hBridge8 : q11EdgeS002G008082P00LogP6 = N3.frac (2281287346980755973069565208124110170945325894126299391566442080231476811476710873807075068862226587468888290221180697441) (111798022475021505498883714363455208772446038993177575294668044132146777591630232934594857672081793247649160098894367138898763254184801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (79430928407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79430928406 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G008082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (148150405143 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148150405142 rfl
  have hInt15 : (0 : Int) * 148150405143 ≤ (10711451671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10711451671 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G008082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1961052246021723941516337762262417061361945361078409676512229154418841574042057784331904780733877407907760469990865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (290530684754708511914948277232807103923207696606395816965418320421207687907062692870188610846622518846829385602946743259018695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10711451671 : Int) * (1964480113329265830751665342397610938496388122608510776859466840186138079411051780174767935934766805574471868191948 : Int) * (290530684754708511914948277232807103923207696606395816965418320421207687907062692870188610846622518846829385602946743259018695 : Int) = (21042433792567033856008128917857676833565014783379485639612844217480898681744241286620542679405678846566008807487133153345108 : Int) * 148150405143 * 1961052246021723941516337762262417061361945361078409676512229154418841574042057784331904780733877407907760469990865 := rfl
  have hBridge21 : (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogH0) = N3.frac (21042433792567033856008128917857676833565014783379485639612844217480898681744241286620542679405678846566008807487133153345108) (290530684754708511914948277232807103923207696606395816965418320421207687907062692870188610846622518846829385602946743259018695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (290530684754708511914948277232807103923207696606395816965418320421207687907062692870188610846622518846829385602946743259018695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (290530684754708511914948277232807103923207696606395816965418320421207687907062692870188610846622518846829385602946743259018695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (21042433792567033856008128917857676833565014783379485639612844217480898681744241286620542679405678846566008807487133153345108 : Int) * (290530684754708511914948277232807103923207696606395816965418320421207687907062692870188610846622518846829385602946743259018695 : Int) = (42084867585134067712016257835715353667130029566758971279225688434961797363488482573241085358811357693132017614974266306690216 : Int) * 1 * 290530684754708511914948277232807103923207696606395816965418320421207687907062692870188610846622518846829385602946743259018695 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogH0)) = N3.frac (42084867585134067712016257835715353667130029566758971279225688434961797363488482573241085358811357693132017614974266306690216) (290530684754708511914948277232807103923207696606395816965418320421207687907062692870188610846622518846829385602946743259018695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (111798022475021505498883714363455208772446038993177575294668044132146777591630232934594857672081793247649160098894367138898763254184801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (16562922323860655637297424617190577532971528371944833592847458345872948930541932815107689984683339509873184800974870437988437530969119358342831543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10711451671 : Int) * (2281287346980755973069565208124110170945325894126299391566442080231476811476710873807075068862226587468888290221180697441 : Int) * (16562922323860655637297424617190577532971528371944833592847458345872948930541932815107689984683339509873184800974870437988437530969119358342831543 : Int) = (24435899164848175372579225247804462665960406698278718702840649327820168359089966666824664377986737049124251136801998941197344873911 : Int) * 148150405143 * 111798022475021505498883714363455208772446038993177575294668044132146777591630232934594857672081793247649160098894367138898763254184801 := rfl
  have hBridge31 : (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogP6) = N3.frac (24435899164848175372579225247804462665960406698278718702840649327820168359089966666824664377986737049124251136801998941197344873911) (16562922323860655637297424617190577532971528371944833592847458345872948930541932815107689984683339509873184800974870437988437530969119358342831543) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (148150405143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (10711451671 : Int) * (10711451671 : Int) * (21948542544035040850449 : Int) = (114735196900168692241 : Int) * 148150405143 * 148150405143 := rfl
  have hBridge36 : (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogY) = N3.frac (114735196900168692241) (21948542544035040850449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G008082P00LogY ^ 2) = (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogY) := pow_two q11EdgeS002G008082P00LogY
  have hBridge38 : (q11EdgeS002G008082P00LogY ^ 2) = N3.frac (114735196900168692241) (21948542544035040850449) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 21948542544035040850449 - (114735196900168692241 : Int) * 1) * (21948542544035040850449 : Int) = (21833807347134872158208 : Int) * 1 * 21948542544035040850449 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G008082P00LogY ^ 2)) = N3.frac (21833807347134872158208) (21948542544035040850449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (16562922323860655637297424617190577532971528371944833592847458345872948930541932815107689984683339509873184800974870437988437530969119358342831543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21948542544035040850449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (16476340258092156105897533388733957745868584244519348367764048962782841197441192824053391835563826581980402140824622499825218642932937381700960256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (21833807347134872158208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (24435899164848175372579225247804462665960406698278718702840649327820168359089966666824664377986737049124251136801998941197344873911 : Int) * 21948542544035040850449 * (16476340258092156105897533388733957745868584244519348367764048962782841197441192824053391835563826581980402140824622499825218642932937381700960256 : Int) = (24435899164848175372579225247804462665960406698278718702840649327820168359089966666824664377986737049124251136801998941197344873911 : Int) * 16562922323860655637297424617190577532971528371944833592847458345872948930541932815107689984683339509873184800974870437988437530969119358342831543 * (21833807347134872158208 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogP6) / ((1 : Rat) - (q11EdgeS002G008082P00LogY ^ 2))) = N3.frac (24435899164848175372579225247804462665960406698278718702840649327820168359089966666824664377986737049124251136801998941197344873911) (16476340258092156105897533388733957745868584244519348367764048962782841197441192824053391835563826581980402140824622499825218642932937381700960256) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16476340258092156105897533388733957745868584244519348367764048962782841197441192824053391835563826581980402140824622499825218642932937381700960256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8238170129046078052948766694366978872934292122259674183882024481391420598720596412026695917781913290990201070412311249912609321466468690850480128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (24435899164848175372579225247804462665960406698278718702840649327820168359089966666824664377986737049124251136801998941197344873911 : Int) * (8238170129046078052948766694366978872934292122259674183882024481391420598720596412026695917781913290990201070412311249912609321466468690850480128 : Int) = (24435899164848175372579225247804462665960406698278718702840649327820168359089966666824664377986737049124251136801998941197344873911 : Int) * 1 * 16476340258092156105897533388733957745868584244519348367764048962782841197441192824053391835563826581980402140824622499825218642932937381700960256 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogP6) / ((1 : Rat) - (q11EdgeS002G008082P00LogY ^ 2)))) = N3.frac (24435899164848175372579225247804462665960406698278718702840649327820168359089966666824664377986737049124251136801998941197344873911) (8238170129046078052948766694366978872934292122259674183882024481391420598720596412026695917781913290990201070412311249912609321466468690850480128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G008082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G008082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G008082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G008082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1270894854513 : Int) * 68719476736 - (79430928407 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS002G008082P00LogUp - q11EdgeS002G008082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1270894854512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (79430928407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1270894854512 : Int) = (1 : Int) * 1099511627776 * (79430928407 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G008082P00LogUp - q11EdgeS002G008082P00LogDown) / q11EdgeS002G008082P00LogDown) = N3.frac (1) (1270894854512) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (290530684754708511914948277232807103923207696606395816965418320421207687907062692870188610846622518846829385602946743259018695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (8238170129046078052948766694366978872934292122259674183882024481391420598720596412026695917781913290990201070412311249912609321466468690850480128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1057231833227580016795091725777095622026567489023324853598193141778565643502476539543425976115345539010409137369579943738784862921530148659144949760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((42084867585134067712016257835715353667130029566758971279225688434961797363488482573241085358811357693132017614974266306690216 : Int) * 8238170129046078052948766694366978872934292122259674183882024481391420598720596412026695917781913290990201070412311249912609321466468690850480128 - (24435899164848175372579225247804462665960406698278718702840649327820168359089966666824664377986737049124251136801998941197344873911 : Int) * 290530684754708511914948277232807103923207696606395816965418320421207687907062692870188610846622518846829385602946743259018695) * (1057231833227580016795091725777095622026567489023324853598193141778565643502476539543425976115345539010409137369579943738784862921530148659144949760 : Int) = (153145481847246602811227341718532827200688823895904049816399630613529281805602587046720105289923353401269834289474351104061517981632812784274130243 : Int) * 290530684754708511914948277232807103923207696606395816965418320421207687907062692870188610846622518846829385602946743259018695 * 8238170129046078052948766694366978872934292122259674183882024481391420598720596412026695917781913290990201070412311249912609321466468690850480128 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogP6) / ((1 : Rat) - (q11EdgeS002G008082P00LogY ^ 2))))) = N3.frac (153145481847246602811227341718532827200688823895904049816399630613529281805602587046720105289923353401269834289474351104061517981632812784274130243) (1057231833227580016795091725777095622026567489023324853598193141778565643502476539543425976115345539010409137369579943738784862921530148659144949760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G008082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1057231833227580016795091725777095622026567489023324853598193141778565643502476539543425976115345539010409137369579943738784862921530148659144949760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (100825484583623887710103199556073724939972638037044988021678270509583057737586645082800481425795129681626237618406290410879598896172537675776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((153145481847246602811227341718532827200688823895904049816399630613529281805602587046720105289923353401269834289474351104061517981632812784274130243 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1057231833227580016795091725777095622026567489023324853598193141778565643502476539543425976115345539010409137369579943738784862921530148659144949760) * (100825484583623887710103199556073724939972638037044988021678270509583057737586645082800481425795129681626237618406290410879598896172537675776000000000000000000000 : Int) = (154378892006596125460358347455110024581061911562235453536853529148876969472266105436989631093690468958935243774747528027973488317812525198439845646080895111087059 : Int) * 1057231833227580016795091725777095622026567489023324853598193141778565643502476539543425976115345539010409137369579943738784862921530148659144949760 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogP6) / ((1 : Rat) - (q11EdgeS002G008082P00LogY ^ 2))))) + ((q11EdgeS002G008082P00LogK : Rat) * L2.lo)) = N3.frac (154378892006596125460358347455110024581061911562235453536853529148876969472266105436989631093690468958935243774747528027973488317812525198439845646080895111087059) (100825484583623887710103199556073724939972638037044988021678270509583057737586645082800481425795129681626237618406290410879598896172537675776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (290530684754708511914948277232807103923207696606395816965418320421207687907062692870188610846622518846829385602946743259018695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (8238170129046078052948766694366978872934292122259674183882024481391420598720596412026695917781913290990201070412311249912609321466468690850480128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3171695499682740050385275177331286866079702467069974560794579425335696930507429618630277928346036617031227412108739831216354588764590445977434849280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((42084867585134067712016257835715353667130029566758971279225688434961797363488482573241085358811357693132017614974266306690216 : Int) * 8238170129046078052948766694366978872934292122259674183882024481391420598720596412026695917781913290990201070412311249912609321466468690850480128 + (24435899164848175372579225247804462665960406698278718702840649327820168359089966666824664377986737049124251136801998941197344873911 : Int) * 290530684754708511914948277232807103923207696606395816965418320421207687907062692870188610846622518846829385602946743259018695) * (3171695499682740050385275177331286866079702467069974560794579425335696930507429618630277928346036617031227412108739831216354588764590445977434849280 : Int) = (459436445541758624076038958250635367605507281123964938962356566453989032716790182669796815144103515195380552655950878985559891484083160308375302199 : Int) * 290530684754708511914948277232807103923207696606395816965418320421207687907062692870188610846622518846829385602946743259018695 * 8238170129046078052948766694366978872934292122259674183882024481391420598720596412026695917781913290990201070412311249912609321466468690850480128 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogP6) / ((1 : Rat) - (q11EdgeS002G008082P00LogY ^ 2))))) = N3.frac (459436445541758624076038958250635367605507281123964938962356566453989032716790182669796815144103515195380552655950878985559891484083160308375302199) (3171695499682740050385275177331286866079702467069974560794579425335696930507429618630277928346036617031227412108739831216354588764590445977434849280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3171695499682740050385275177331286866079702467069974560794579425335696930507429618630277928346036617031227412108739831216354588764590445977434849280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1270894854512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3171695499682740050385275177331286866079702467069974560794579425335696930507429618630277928346036617031227412108739831216354588764590445977434849280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((459436445541758624076038958250635367605507281123964938962356566453989032716790182669796815144103515195380552655950878985559891484083160308375302199 : Int) * 1270894854512 + (1 : Int) * 3171695499682740050385275177331286866079702467069974560794579425335696930507429618630277928346036617031227412108739831216354588764590445977434849280) * (3171695499682740050385275177331286866079702467069974560794579425335696930507429618630277928346036617031227412108739831216354588764590445977434849280 : Int) = (459436445544254263655050875932010425974000176903218239667036486890584380015126854598566033050701820109256381836959430674472750491137547812530499639 : Int) * 3171695499682740050385275177331286866079702467069974560794579425335696930507429618630277928346036617031227412108739831216354588764590445977434849280 * 1270894854512 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogP6) / ((1 : Rat) - (q11EdgeS002G008082P00LogY ^ 2))))) + ((q11EdgeS002G008082P00LogUp - q11EdgeS002G008082P00LogDown) / q11EdgeS002G008082P00LogDown)) = N3.frac (459436445544254263655050875932010425974000176903218239667036486890584380015126854598566033050701820109256381836959430674472750491137547812530499639) (3171695499682740050385275177331286866079702467069974560794579425335696930507429618630277928346036617031227412108739831216354588764590445977434849280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G008082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3171695499682740050385275177331286866079702467069974560794579425335696930507429618630277928346036617031227412108739831216354588764590445977434849280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (302476453750871663130309598668221174819917914111134964065034811528749173212759935248401444277385389044878712855218871232638796688517613027328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((459436445544254263655050875932010425974000176903218239667036486890584380015126854598566033050701820109256381836959430674472750491137547812530499639 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3171695499682740050385275177331286866079702467069974560794579425335696930507429618630277928346036617031227412108739831216354588764590445977434849280) * (302476453750871663130309598668221174819917914111134964065034811528749173212759935248401444277385389044878712855218871232638796688517613027328000000000000000000000 : Int) = (463136676020028173518117301750989999630551481716026950052813414135791873737376724772451619477546113444828214656421505840316820713101785831119404385860138039784583 : Int) * 3171695499682740050385275177331286866079702467069974560794579425335696930507429618630277928346036617031227412108739831216354588764590445977434849280 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogP6) / ((1 : Rat) - (q11EdgeS002G008082P00LogY ^ 2))))) + ((q11EdgeS002G008082P00LogUp - q11EdgeS002G008082P00LogDown) / q11EdgeS002G008082P00LogDown)) + ((q11EdgeS002G008082P00LogK : Rat) * L2.hi)) = N3.frac (463136676020028173518117301750989999630551481716026950052813414135791873737376724772451619477546113444828214656421505840316820713101785831119404385860138039784583) (302476453750871663130309598668221174819917914111134964065034811528749173212759935248401444277385389044878712855218871232638796688517613027328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (100825484583623887710103199556073724939972638037044988021678270509583057737586645082800481425795129681626237618406290410879598896172537675776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1683516697642 : Int) * 100825484583623887710103199556073724939972638037044988021678270509583057737586645082800481425795129681626237618406290410879598896172537675776000000000000000000000 ≤ (154378892006596125460358347455110024581061911562235453536853529148876969472266105436989631093690468958935243774747528027973488317812525198439845646080895111087059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50952003234956014978052401870164574462683153240191564888754670114680727818328941934974292477151583067476237905679760737030535164374482220399378566452585938550784 rfl
  have hInt114 : (154378892006596125460358347455110024581061911562235453536853529148876969472266105436989631093690468958935243774747528027973488317812525198439845646080895111087059 : Int) * 1099511627776 < ((1683516697642 : Int)+1) * 100825484583623887710103199556073724939972638037044988021678270509583057737586645082800481425795129681626237618406290410879598896172537675776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49873481348667872732050797685909150477289484796853423132923600394902329919257703147826188948643546614149999712726529673849063731798055455376621433547414061449215 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogP6) / ((1 : Rat) - (q11EdgeS002G008082P00LogY ^ 2))))) + ((q11EdgeS002G008082P00LogK : Rat) * L2.lo))) = N3.frac (1683516697642) 1099511627776 := root129_rdn_cert (1683516697642 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (302476453750871663130309598668221174819917914111134964065034811528749173212759935248401444277385389044878712855218871232638796688517613027328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1683516697644 : Int)-1) * 302476453750871663130309598668221174819917914111134964065034811528749173212759935248401444277385389044878712855218871232638796688517613027328000000000000000000000 < (463136676020028173518117301750989999630551481716026950052813414135791873737376724772451619477546113444828214656421505840316820713101785831119404385860138039784583 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114039296439355545031606471331306297442649242612645156137818954123944567566510969348543244572428478087424782113718472121241648338398880328769973995604702719377407 rfl
  have hInt118 : (463136676020028173518117301750989999630551481716026950052813414135791873737376724772451619477546113444828214656421505840316820713101785831119404385860138039784583 : Int) * 1099511627776 ≤ (1683516697644 : Int) * 302476453750871663130309598668221174819917914111134964065034811528749173212759935248401444277385389044878712855218871232638796688517613027328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188437157311516118098703127336914877377268671498489807927215857404804605646248965899858199704956910957453930741500399111397148350118732698558026004395297280622592 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogP6) / ((1 : Rat) - (q11EdgeS002G008082P00LogY ^ 2))))) + ((q11EdgeS002G008082P00LogUp - q11EdgeS002G008082P00LogDown) / q11EdgeS002G008082P00LogDown)) + ((q11EdgeS002G008082P00LogK : Rat) * L2.hi))) = N3.frac (1683516697644) 1099511627776 := root129_rup_cert (1683516697644 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G008082P00LogPositive.lo = N3.frac (841758348821) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G008082P00LogPositive.hi = N3.frac (420879174411) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1683516697642 : Int) * 549755813888 = (841758348821 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogP6) / ((1 : Rat) - (q11EdgeS002G008082P00LogY ^ 2))))) + ((q11EdgeS002G008082P00LogK : Rat) * L2.lo))) = q11EdgeS002G008082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1683516697644 : Int) * 274877906944 = (420879174411 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G008082P00LogY * q11EdgeS002G008082P00LogP6) / ((1 : Rat) - (q11EdgeS002G008082P00LogY ^ 2))))) + ((q11EdgeS002G008082P00LogUp - q11EdgeS002G008082P00LogDown) / q11EdgeS002G008082P00LogDown)) + ((q11EdgeS002G008082P00LogK : Rat) * L2.hi))) = q11EdgeS002G008082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G008082P00LogValue : QI := ⟨((841758348821 : Rat) / 549755813888), ((420879174411 : Rat) / 274877906944)⟩
theorem q11EdgeS002G008082P00LogValue_exact : logI q11EdgeS002G008082P00LogArgument = q11EdgeS002G008082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G008082P00LogArgument q11EdgeS002G008082P00LogK q11EdgeS002G008082P00LogPositive q11EdgeS002G008082P00LogValue q11EdgeS002G008082P00LogK_exact q11EdgeS002G008082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P00LogArgument = N3.frac (116658101692385680436459077387485674769333201) (25231619049680380424685904096213230025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25231619049680380424685904096213230025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25231619049680380424685904096213230024999999 rfl
  have hInt7 : (0 : Int) * 25231619049680380424685904096213230025000000 < (116658101692385680436459077387485674769333201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116658101692385680436459077387485674769333200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G008082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G008082P00LogPositive.lo = N3.frac (841758348821) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G008082P00LogPositive.hi = N3.frac (420879174411) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G008082P00LogValue.lo = N3.frac (841758348821) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G008082P00LogValue.hi = N3.frac (420879174411) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (841758348821 : Int) * 549755813888 = (841758348821 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G008082P00LogPositive.lo = q11EdgeS002G008082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (420879174411 : Int) * 274877906944 = (420879174411 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G008082P00LogPositive.hi = q11EdgeS002G008082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G008082P00AtanMagnitude : Rat := ((1196972441825708095039 : Rat) / 86489601650000000000)
def q11EdgeS002G008082P00AtanReduced : Rat := ((86489601650000000000 : Rat) / 1196972441825708095039)
def q11EdgeS002G008082P00AtanRatio : Rat := ((86489601650000000000 : Rat) / 1196972441825708095039)
def q11EdgeS002G008082P00AtanDown : Rat := ((39723689273 : Rat) / 549755813888)
def q11EdgeS002G008082P00AtanUp : Rat := ((79447378547 : Rat) / 1099511627776)
def q11EdgeS002G008082P00AtanIndex : Nat := 0
theorem q11EdgeS002G008082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G008082P00AtanArgument = q11EdgeS002G008082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G008082P00AtanArgument = N3.frac (1196972441825708095039) (86489601650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (86489601650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86489601649999999999 rfl
  have hInt5 : (0 : Int) * 86489601650000000000 ≤ (1196972441825708095039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1196972441825708095039 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G008082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G008082P00AtanMagnitude = N3.frac (1196972441825708095039) (86489601650000000000) := rfl
  have hInt8 : (86489601650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86489601650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1196972441825708095039 : Int) * 86489601650000000000 = (1196972441825708095039 : Int) * 86489601650000000000 := rfl
  have hBridge11 : q11EdgeS002G008082P00AtanArgument = q11EdgeS002G008082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G008082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G008082P00AtanMagnitude = q11EdgeS002G008082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G008082P00AtanMagnitude = N3.frac (1196972441825708095039) (86489601650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (86489601650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86489601649999999999 rfl
  have hInt5 : (1 : Int) * 86489601650000000000 < (1196972441825708095039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1110482840175708095038 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G008082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (86489601650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1196972441825708095039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1196972441825708095039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 86489601650000000000 * (1196972441825708095039 : Int) = (86489601650000000000 : Int) * 1 * (1196972441825708095039 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G008082P00AtanMagnitude) = N3.frac (86489601650000000000) (1196972441825708095039) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G008082P00AtanReduced = N3.frac (86489601650000000000) (1196972441825708095039) := rfl
  have hInt14 : (1196972441825708095039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1196972441825708095039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (86489601650000000000 : Int) * 1196972441825708095039 = (86489601650000000000 : Int) * 1196972441825708095039 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G008082P00AtanMagnitude) = q11EdgeS002G008082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G008082P00AtanIndex_exact : atIdx q11EdgeS002G008082P00AtanReduced = q11EdgeS002G008082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G008082P00AtanReduced = N3.frac (86489601650000000000) (1196972441825708095039) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1196972441825708095039 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1196972441825708095038 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (86489601650000000000 : Int) * 8 < (1 : Int) * 1196972441825708095039 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 505055628625708095038 rfl
  have hBridge13 : q11EdgeS002G008082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G008082P00AtanIndex]
theorem q11EdgeS002G008082P00AtanRatio_exact : (q11EdgeS002G008082P00AtanReduced - (q11EdgeS002G008082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G008082P00AtanReduced * ((q11EdgeS002G008082P00AtanIndex : Rat) / 4)) = q11EdgeS002G008082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G008082P00AtanReduced = N3.frac (86489601650000000000) (1196972441825708095039) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G008082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G008082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G008082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G008082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1196972441825708095039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1196972441825708095039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((86489601650000000000 : Int) * 1 - (0 : Int) * 1196972441825708095039) * (1196972441825708095039 : Int) = (86489601650000000000 : Int) * 1196972441825708095039 * 1 := rfl
  have hBridge16 : (q11EdgeS002G008082P00AtanReduced - ((q11EdgeS002G008082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (86489601650000000000) (1196972441825708095039) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1196972441825708095039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (86489601650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1196972441825708095039 * 1 := rfl
  have hBridge22 : (q11EdgeS002G008082P00AtanReduced * ((q11EdgeS002G008082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G008082P00AtanReduced * ((q11EdgeS002G008082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1196972441825708095039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1196972441825708095039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (86489601650000000000 : Int) * 1 * (1196972441825708095039 : Int) = (86489601650000000000 : Int) * 1196972441825708095039 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G008082P00AtanReduced - ((q11EdgeS002G008082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G008082P00AtanReduced * ((q11EdgeS002G008082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (86489601650000000000) (1196972441825708095039) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G008082P00AtanRatio = N3.frac (86489601650000000000) (1196972441825708095039) := rfl
  have hInt35 : (1196972441825708095039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1196972441825708095039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (86489601650000000000 : Int) * 1196972441825708095039 = (86489601650000000000 : Int) * 1196972441825708095039 := rfl
  have hBridge38 : ((q11EdgeS002G008082P00AtanReduced - ((q11EdgeS002G008082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G008082P00AtanReduced * ((q11EdgeS002G008082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G008082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G008082P00AtanDown_exact : rdn q11EdgeS002G008082P00AtanRatio = q11EdgeS002G008082P00AtanDown := by
  have hBridge1 : q11EdgeS002G008082P00AtanRatio = N3.frac (86489601650000000000) (1196972441825708095039) := rfl
  have hInt2 : 0 < (1196972441825708095039 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (79447378546 : Int) * 1196972441825708095039 ≤ (86489601650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1032321049340022366706 rfl
  have hInt4 : (86489601650000000000 : Int) * 1099511627776 < ((79447378546 : Int)+1) * 1196972441825708095039 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164651392485685728332 rfl
  have hBridge5 : (rdn q11EdgeS002G008082P00AtanRatio) = N3.frac (79447378546) 1099511627776 := root129_rdn_cert (79447378546 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G008082P00AtanDown = N3.frac (39723689273) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79447378546 : Int) * 549755813888 = (39723689273 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G008082P00AtanRatio) = q11EdgeS002G008082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G008082P00AtanUp_exact : rup q11EdgeS002G008082P00AtanRatio = q11EdgeS002G008082P00AtanUp := by
  have hBridge1 : q11EdgeS002G008082P00AtanRatio = N3.frac (86489601650000000000) (1196972441825708095039) := rfl
  have hInt2 : 0 < (1196972441825708095039 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((79447378547 : Int)-1) * 1196972441825708095039 < (86489601650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1032321049340022366705 rfl
  have hInt4 : (86489601650000000000 : Int) * 1099511627776 ≤ (79447378547 : Int) * 1196972441825708095039 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164651392485685728333 rfl
  have hBridge5 : (rup q11EdgeS002G008082P00AtanRatio) = N3.frac (79447378547) 1099511627776 := root129_rup_cert (79447378547 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G008082P00AtanUp = N3.frac (79447378547) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79447378547 : Int) * 1099511627776 = (79447378547 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G008082P00AtanRatio) = q11EdgeS002G008082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G008082P00AtanH0 : Rat := ((8722629486585808336873694805906300100182639029139893526244448800948209834103734826945962861567244345643482505226224851957 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G008082P00AtanH1 : Rat := ((9606895706233387736448222899628588064704670513722726389908656395641507888916339211225482872880507 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G008082P00AtanH2 : Rat := ((19060581061727162737796193942338035903104289822230014866636648255550281237 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G008082P00AtanH3 : Rat := ((9006475978941057861376743406161602016228316860895 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G008082P00AtanH4 : Rat := ((3310344260535109533025223 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G008082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G008082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G008082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G008082P00AtanP1 : Rat := ((1577971489457855268529 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G008082P00AtanP2 : Rat := ((2489994021541842240864033386281762697823841 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G008082P00AtanP3 : Rat := ((3929139574913535757987960198896902360883801087336839204993199889 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G008082P00AtanP4 : Rat := ((6200070227314116321446963025556502249506332437793478017465526559396221133797067993281 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G008082P00AtanP5 : Rat := ((9783534051338159421298429678753779846183063538903688777700721017031039218323765900514382968865543422753649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G008082P00AtanP6 : Rat := ((15438137799151720474783709647168097410671514816613358080437614203200870723005409405755664852939548509033409623033742731509612321 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G008082P00AtanH6_exact : hsum (-q11EdgeS002G008082P00AtanDown ^ 2) 6 0 = q11EdgeS002G008082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G008082P00AtanDown = N3.frac (39723689273) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39723689273 : Int) * (39723689273 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1577971489457855268529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanDown) = N3.frac (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P00AtanDown ^ 2) = (q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanDown) := pow_two q11EdgeS002G008082P00AtanDown
  have hBridge8 : (q11EdgeS002G008082P00AtanDown ^ 2) = N3.frac (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P00AtanDown ^ 2)) = N3.frac (-1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G008082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G008082P00AtanH5_exact : hsum (-q11EdgeS002G008082P00AtanDown ^ 2) 5 1 = q11EdgeS002G008082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G008082P00AtanDown = N3.frac (39723689273) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39723689273 : Int) * (39723689273 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1577971489457855268529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanDown) = N3.frac (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P00AtanDown ^ 2) = (q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanDown) := pow_two q11EdgeS002G008082P00AtanDown
  have hBridge8 : (q11EdgeS002G008082P00AtanDown ^ 2) = N3.frac (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P00AtanDown ^ 2)) = N3.frac (-1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1577971489457855268529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P00AtanDown ^ 2)) * q11EdgeS002G008082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G008082P00AtanDown ^ 2)) * q11EdgeS002G008082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G008082P00AtanDown ^ 2)) * q11EdgeS002G008082P00AtanH6)) = q11EdgeS002G008082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P00AtanDown ^ 2) 5 0 q11EdgeS002G008082P00AtanH6 q11EdgeS002G008082P00AtanH5 q11EdgeS002G008082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_256deb90cfb34ebf : q11EdgeS002G008082P00AtanH4 = N3.frac (3310344260535109533025223) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G008082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P00AtanH4_exact : hsum (-q11EdgeS002G008082P00AtanDown ^ 2) 4 2 = q11EdgeS002G008082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G008082P00AtanDown = N3.frac (39723689273) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39723689273 : Int) * (39723689273 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1577971489457855268529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanDown) = N3.frac (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P00AtanDown ^ 2) = (q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanDown) := pow_two q11EdgeS002G008082P00AtanDown
  have hBridge8 : (q11EdgeS002G008082P00AtanDown ^ 2) = N3.frac (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P00AtanDown ^ 2)) = N3.frac (-1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P00AtanH4 = N3.frac (3310344260535109533025223) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_256deb90cfb34ebf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1577971489457855268529 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1577971489457855268529 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P00AtanDown ^ 2)) * q11EdgeS002G008082P00AtanH5) = N3.frac (-1577971489457855268529) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1577971489457855268529 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3310344260535109533025223 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G008082P00AtanDown ^ 2)) * q11EdgeS002G008082P00AtanH5)) = N3.frac (3310344260535109533025223) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3310344260535109533025223 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3310344260535109533025223 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G008082P00AtanDown ^ 2)) * q11EdgeS002G008082P00AtanH5)) = q11EdgeS002G008082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P00AtanDown ^ 2) 4 1 q11EdgeS002G008082P00AtanH5 q11EdgeS002G008082P00AtanH4 q11EdgeS002G008082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0f7638d8450ca884 : q11EdgeS002G008082P00AtanH3 = N3.frac (9006475978941057861376743406161602016228316860895) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G008082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P00AtanH3_exact : hsum (-q11EdgeS002G008082P00AtanDown ^ 2) 3 3 = q11EdgeS002G008082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G008082P00AtanDown = N3.frac (39723689273) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39723689273 : Int) * (39723689273 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1577971489457855268529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanDown) = N3.frac (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P00AtanDown ^ 2) = (q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanDown) := pow_two q11EdgeS002G008082P00AtanDown
  have hBridge8 : (q11EdgeS002G008082P00AtanDown ^ 2) = N3.frac (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P00AtanDown ^ 2)) = N3.frac (-1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P00AtanH3 = N3.frac (9006475978941057861376743406161602016228316860895) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0f7638d8450ca884
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P00AtanH4 = N3.frac (3310344260535109533025223) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_256deb90cfb34ebf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1577971489457855268529 : Int) * (3310344260535109533025223 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5223628863414849286936642324342738270395106967 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P00AtanDown ^ 2)) * q11EdgeS002G008082P00AtanH4) = N3.frac (-5223628863414849286936642324342738270395106967) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5223628863414849286936642324342738270395106967 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9006475978941057861376743406161602016228316860895 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G008082P00AtanDown ^ 2)) * q11EdgeS002G008082P00AtanH4)) = N3.frac (9006475978941057861376743406161602016228316860895) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9006475978941057861376743406161602016228316860895 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9006475978941057861376743406161602016228316860895 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G008082P00AtanDown ^ 2)) * q11EdgeS002G008082P00AtanH4)) = q11EdgeS002G008082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P00AtanDown ^ 2) 3 2 q11EdgeS002G008082P00AtanH4 q11EdgeS002G008082P00AtanH3 q11EdgeS002G008082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7bfbe9f74e059a95 : q11EdgeS002G008082P00AtanH2 = N3.frac (19060581061727162737796193942338035903104289822230014866636648255550281237) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G008082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P00AtanH2_exact : hsum (-q11EdgeS002G008082P00AtanDown ^ 2) 2 4 = q11EdgeS002G008082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G008082P00AtanDown = N3.frac (39723689273) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39723689273 : Int) * (39723689273 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1577971489457855268529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanDown) = N3.frac (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P00AtanDown ^ 2) = (q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanDown) := pow_two q11EdgeS002G008082P00AtanDown
  have hBridge8 : (q11EdgeS002G008082P00AtanDown ^ 2) = N3.frac (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P00AtanDown ^ 2)) = N3.frac (-1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P00AtanH2 = N3.frac (19060581061727162737796193942338035903104289822230014866636648255550281237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7bfbe9f74e059a95
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P00AtanH3 = N3.frac (9006475978941057861376743406161602016228316860895) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0f7638d8450ca884
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1577971489457855268529 : Int) * (9006475978941057861376743406161602016228316860895 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-14211962315256016194589861578775730218036849725259332854773778564273455 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P00AtanDown ^ 2)) * q11EdgeS002G008082P00AtanH3) = N3.frac (-14211962315256016194589861578775730218036849725259332854773778564273455) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-14211962315256016194589861578775730218036849725259332854773778564273455 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19060581061727162737796193942338035903104289822230014866636648255550281237 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G008082P00AtanDown ^ 2)) * q11EdgeS002G008082P00AtanH3)) = N3.frac (19060581061727162737796193942338035903104289822230014866636648255550281237) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19060581061727162737796193942338035903104289822230014866636648255550281237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19060581061727162737796193942338035903104289822230014866636648255550281237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G008082P00AtanDown ^ 2)) * q11EdgeS002G008082P00AtanH3)) = q11EdgeS002G008082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P00AtanDown ^ 2) 2 3 q11EdgeS002G008082P00AtanH3 q11EdgeS002G008082P00AtanH2 q11EdgeS002G008082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2934147585f25c63 : q11EdgeS002G008082P00AtanH1 = N3.frac (9606895706233387736448222899628588064704670513722726389908656395641507888916339211225482872880507) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G008082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P00AtanH1_exact : hsum (-q11EdgeS002G008082P00AtanDown ^ 2) 1 5 = q11EdgeS002G008082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G008082P00AtanDown = N3.frac (39723689273) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39723689273 : Int) * (39723689273 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1577971489457855268529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanDown) = N3.frac (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P00AtanDown ^ 2) = (q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanDown) := pow_two q11EdgeS002G008082P00AtanDown
  have hBridge8 : (q11EdgeS002G008082P00AtanDown ^ 2) = N3.frac (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P00AtanDown ^ 2)) = N3.frac (-1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P00AtanH1 = N3.frac (9606895706233387736448222899628588064704670513722726389908656395641507888916339211225482872880507) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2934147585f25c63
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P00AtanH2 = N3.frac (19060581061727162737796193942338035903104289822230014866636648255550281237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7bfbe9f74e059a95
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1577971489457855268529 : Int) * (19060581061727162737796193942338035903104289822230014866636648255550281237 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-30077053487905799357441438753570889850500280503578099500847733400147514508035145323428105290373 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P00AtanDown ^ 2)) * q11EdgeS002G008082P00AtanH2) = N3.frac (-30077053487905799357441438753570889850500280503578099500847733400147514508035145323428105290373) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-30077053487905799357441438753570889850500280503578099500847733400147514508035145323428105290373 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9606895706233387736448222899628588064704670513722726389908656395641507888916339211225482872880507 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G008082P00AtanDown ^ 2)) * q11EdgeS002G008082P00AtanH2)) = N3.frac (9606895706233387736448222899628588064704670513722726389908656395641507888916339211225482872880507) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9606895706233387736448222899628588064704670513722726389908656395641507888916339211225482872880507 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9606895706233387736448222899628588064704670513722726389908656395641507888916339211225482872880507 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G008082P00AtanDown ^ 2)) * q11EdgeS002G008082P00AtanH2)) = q11EdgeS002G008082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P00AtanDown ^ 2) 1 4 q11EdgeS002G008082P00AtanH2 q11EdgeS002G008082P00AtanH1 q11EdgeS002G008082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_142ee136e24256b6 : q11EdgeS002G008082P00AtanH0 = N3.frac (8722629486585808336873694805906300100182639029139893526244448800948209834103734826945962861567244345643482505226224851957) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G008082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P00AtanH0_exact : hsum (-q11EdgeS002G008082P00AtanDown ^ 2) 0 6 = q11EdgeS002G008082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G008082P00AtanDown = N3.frac (39723689273) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39723689273 : Int) * (39723689273 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1577971489457855268529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanDown) = N3.frac (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P00AtanDown ^ 2) = (q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanDown) := pow_two q11EdgeS002G008082P00AtanDown
  have hBridge8 : (q11EdgeS002G008082P00AtanDown ^ 2) = N3.frac (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P00AtanDown ^ 2)) = N3.frac (-1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P00AtanH0 = N3.frac (8722629486585808336873694805906300100182639029139893526244448800948209834103734826945962861567244345643482505226224851957) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_142ee136e24256b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P00AtanH1 = N3.frac (9606895706233387736448222899628588064704670513722726389908656395641507888916339211225482872880507) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2934147585f25c63
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1577971489457855268529 : Int) * (9606895706233387736448222899628588064704670513722726389908656395641507888916339211225482872880507 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-15159407526631373241305126701547697231843951478523926839764744377321425943486598241264823116034546861795317904214664203 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P00AtanDown ^ 2)) * q11EdgeS002G008082P00AtanH1) = N3.frac (-15159407526631373241305126701547697231843951478523926839764744377321425943486598241264823116034546861795317904214664203) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-15159407526631373241305126701547697231843951478523926839764744377321425943486598241264823116034546861795317904214664203 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8722629486585808336873694805906300100182639029139893526244448800948209834103734826945962861567244345643482505226224851957 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G008082P00AtanDown ^ 2)) * q11EdgeS002G008082P00AtanH1)) = N3.frac (8722629486585808336873694805906300100182639029139893526244448800948209834103734826945962861567244345643482505226224851957) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8722629486585808336873694805906300100182639029139893526244448800948209834103734826945962861567244345643482505226224851957 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8722629486585808336873694805906300100182639029139893526244448800948209834103734826945962861567244345643482505226224851957 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G008082P00AtanDown ^ 2)) * q11EdgeS002G008082P00AtanH1)) = q11EdgeS002G008082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P00AtanDown ^ 2) 0 5 q11EdgeS002G008082P00AtanH1 q11EdgeS002G008082P00AtanH0 q11EdgeS002G008082P00AtanH1_exact hBridge33
theorem q11EdgeS002G008082P00AtanP0_exact : (q11EdgeS002G008082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G008082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G008082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G008082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_09c98b584265a111 : q11EdgeS002G008082P00AtanP1 = N3.frac (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G008082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P00AtanP1_exact : (q11EdgeS002G008082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G008082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G008082P00AtanP1 = N3.frac (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_09c98b584265a111
  have hBridge2 : q11EdgeS002G008082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G008082P00AtanDown = N3.frac (39723689273) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39723689273 : Int) * (39723689273 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1577971489457855268529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanDown) = N3.frac (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P00AtanDown ^ 2) = (q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanDown) := pow_two q11EdgeS002G008082P00AtanDown
  have hBridge10 : (q11EdgeS002G008082P00AtanDown ^ 2) = N3.frac (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1577971489457855268529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1577971489457855268529 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P00AtanP0 * (q11EdgeS002G008082P00AtanDown ^ 2)) = N3.frac (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1577971489457855268529 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1577971489457855268529 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P00AtanP0 * (q11EdgeS002G008082P00AtanDown ^ 2)) = q11EdgeS002G008082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P00AtanDown ^ 2) 0 q11EdgeS002G008082P00AtanP0 q11EdgeS002G008082P00AtanP1 q11EdgeS002G008082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2e7f245d3398f4d4 : q11EdgeS002G008082P00AtanP2 = N3.frac (2489994021541842240864033386281762697823841) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G008082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P00AtanP2_exact : (q11EdgeS002G008082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G008082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G008082P00AtanP2 = N3.frac (2489994021541842240864033386281762697823841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2e7f245d3398f4d4
  have hBridge2 : q11EdgeS002G008082P00AtanP1 = N3.frac (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_09c98b584265a111
  have hBridge3 : q11EdgeS002G008082P00AtanDown = N3.frac (39723689273) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39723689273 : Int) * (39723689273 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1577971489457855268529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanDown) = N3.frac (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P00AtanDown ^ 2) = (q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanDown) := pow_two q11EdgeS002G008082P00AtanDown
  have hBridge10 : (q11EdgeS002G008082P00AtanDown ^ 2) = N3.frac (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1577971489457855268529 : Int) * (1577971489457855268529 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2489994021541842240864033386281762697823841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P00AtanP1 * (q11EdgeS002G008082P00AtanDown ^ 2)) = N3.frac (2489994021541842240864033386281762697823841) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2489994021541842240864033386281762697823841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2489994021541842240864033386281762697823841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P00AtanP1 * (q11EdgeS002G008082P00AtanDown ^ 2)) = q11EdgeS002G008082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P00AtanDown ^ 2) 1 q11EdgeS002G008082P00AtanP1 q11EdgeS002G008082P00AtanP2 q11EdgeS002G008082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8120b81919b2c7cd : q11EdgeS002G008082P00AtanP3 = N3.frac (3929139574913535757987960198896902360883801087336839204993199889) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G008082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P00AtanP3_exact : (q11EdgeS002G008082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G008082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G008082P00AtanP3 = N3.frac (3929139574913535757987960198896902360883801087336839204993199889) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8120b81919b2c7cd
  have hBridge2 : q11EdgeS002G008082P00AtanP2 = N3.frac (2489994021541842240864033386281762697823841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2e7f245d3398f4d4
  have hBridge3 : q11EdgeS002G008082P00AtanDown = N3.frac (39723689273) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39723689273 : Int) * (39723689273 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1577971489457855268529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanDown) = N3.frac (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P00AtanDown ^ 2) = (q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanDown) := pow_two q11EdgeS002G008082P00AtanDown
  have hBridge10 : (q11EdgeS002G008082P00AtanDown ^ 2) = N3.frac (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2489994021541842240864033386281762697823841 : Int) * (1577971489457855268529 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3929139574913535757987960198896902360883801087336839204993199889 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P00AtanP2 * (q11EdgeS002G008082P00AtanDown ^ 2)) = N3.frac (3929139574913535757987960198896902360883801087336839204993199889) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3929139574913535757987960198896902360883801087336839204993199889 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3929139574913535757987960198896902360883801087336839204993199889 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P00AtanP2 * (q11EdgeS002G008082P00AtanDown ^ 2)) = q11EdgeS002G008082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P00AtanDown ^ 2) 2 q11EdgeS002G008082P00AtanP2 q11EdgeS002G008082P00AtanP3 q11EdgeS002G008082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_79dcd250042c05f6 : q11EdgeS002G008082P00AtanP4 = N3.frac (6200070227314116321446963025556502249506332437793478017465526559396221133797067993281) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G008082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P00AtanP4_exact : (q11EdgeS002G008082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G008082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G008082P00AtanP4 = N3.frac (6200070227314116321446963025556502249506332437793478017465526559396221133797067993281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_79dcd250042c05f6
  have hBridge2 : q11EdgeS002G008082P00AtanP3 = N3.frac (3929139574913535757987960198896902360883801087336839204993199889) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8120b81919b2c7cd
  have hBridge3 : q11EdgeS002G008082P00AtanDown = N3.frac (39723689273) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39723689273 : Int) * (39723689273 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1577971489457855268529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanDown) = N3.frac (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P00AtanDown ^ 2) = (q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanDown) := pow_two q11EdgeS002G008082P00AtanDown
  have hBridge10 : (q11EdgeS002G008082P00AtanDown ^ 2) = N3.frac (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3929139574913535757987960198896902360883801087336839204993199889 : Int) * (1577971489457855268529 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (6200070227314116321446963025556502249506332437793478017465526559396221133797067993281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P00AtanP3 * (q11EdgeS002G008082P00AtanDown ^ 2)) = N3.frac (6200070227314116321446963025556502249506332437793478017465526559396221133797067993281) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6200070227314116321446963025556502249506332437793478017465526559396221133797067993281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (6200070227314116321446963025556502249506332437793478017465526559396221133797067993281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P00AtanP3 * (q11EdgeS002G008082P00AtanDown ^ 2)) = q11EdgeS002G008082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P00AtanDown ^ 2) 3 q11EdgeS002G008082P00AtanP3 q11EdgeS002G008082P00AtanP4 q11EdgeS002G008082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_79a10326cb5f5ef6 : q11EdgeS002G008082P00AtanP5 = N3.frac (9783534051338159421298429678753779846183063538903688777700721017031039218323765900514382968865543422753649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G008082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P00AtanP5_exact : (q11EdgeS002G008082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G008082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G008082P00AtanP5 = N3.frac (9783534051338159421298429678753779846183063538903688777700721017031039218323765900514382968865543422753649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_79a10326cb5f5ef6
  have hBridge2 : q11EdgeS002G008082P00AtanP4 = N3.frac (6200070227314116321446963025556502249506332437793478017465526559396221133797067993281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_79dcd250042c05f6
  have hBridge3 : q11EdgeS002G008082P00AtanDown = N3.frac (39723689273) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39723689273 : Int) * (39723689273 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1577971489457855268529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanDown) = N3.frac (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P00AtanDown ^ 2) = (q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanDown) := pow_two q11EdgeS002G008082P00AtanDown
  have hBridge10 : (q11EdgeS002G008082P00AtanDown ^ 2) = N3.frac (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6200070227314116321446963025556502249506332437793478017465526559396221133797067993281 : Int) * (1577971489457855268529 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (9783534051338159421298429678753779846183063538903688777700721017031039218323765900514382968865543422753649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P00AtanP4 * (q11EdgeS002G008082P00AtanDown ^ 2)) = N3.frac (9783534051338159421298429678753779846183063538903688777700721017031039218323765900514382968865543422753649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9783534051338159421298429678753779846183063538903688777700721017031039218323765900514382968865543422753649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (9783534051338159421298429678753779846183063538903688777700721017031039218323765900514382968865543422753649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P00AtanP4 * (q11EdgeS002G008082P00AtanDown ^ 2)) = q11EdgeS002G008082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P00AtanDown ^ 2) 4 q11EdgeS002G008082P00AtanP4 q11EdgeS002G008082P00AtanP5 q11EdgeS002G008082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9e0a80b06884ea0c : q11EdgeS002G008082P00AtanP6 = N3.frac (15438137799151720474783709647168097410671514816613358080437614203200870723005409405755664852939548509033409623033742731509612321) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G008082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P00AtanP6_exact : (q11EdgeS002G008082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G008082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G008082P00AtanP6 = N3.frac (15438137799151720474783709647168097410671514816613358080437614203200870723005409405755664852939548509033409623033742731509612321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9e0a80b06884ea0c
  have hBridge2 : q11EdgeS002G008082P00AtanP5 = N3.frac (9783534051338159421298429678753779846183063538903688777700721017031039218323765900514382968865543422753649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_79a10326cb5f5ef6
  have hBridge3 : q11EdgeS002G008082P00AtanDown = N3.frac (39723689273) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39723689273 : Int) * (39723689273 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1577971489457855268529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanDown) = N3.frac (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P00AtanDown ^ 2) = (q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanDown) := pow_two q11EdgeS002G008082P00AtanDown
  have hBridge10 : (q11EdgeS002G008082P00AtanDown ^ 2) = N3.frac (1577971489457855268529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9783534051338159421298429678753779846183063538903688777700721017031039218323765900514382968865543422753649 : Int) * (1577971489457855268529 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (15438137799151720474783709647168097410671514816613358080437614203200870723005409405755664852939548509033409623033742731509612321 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P00AtanP5 * (q11EdgeS002G008082P00AtanDown ^ 2)) = N3.frac (15438137799151720474783709647168097410671514816613358080437614203200870723005409405755664852939548509033409623033742731509612321) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15438137799151720474783709647168097410671514816613358080437614203200870723005409405755664852939548509033409623033742731509612321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (15438137799151720474783709647168097410671514816613358080437614203200870723005409405755664852939548509033409623033742731509612321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P00AtanP5 * (q11EdgeS002G008082P00AtanDown ^ 2)) = q11EdgeS002G008082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P00AtanDown ^ 2) 5 q11EdgeS002G008082P00AtanP5 q11EdgeS002G008082P00AtanP6 q11EdgeS002G008082P00AtanP5_exact hBridge19
def q11EdgeS002G008082P00AtanSeries : QI := ⟨((1361382035384556812761725086263846808742875610288058456619543262763250703334076813429411780412564976849244972989379034246119722527290394744649271109631844447 : Rat) / (45045 * 2 ^ 507)), ((1361382035401726487877768113794903804908640906183045332153184683971031948056305762745691824662821998613490673482572000908047518951101332745038892412073172897 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G008082P00AtanShifted : QI := ⟨((1361382035384556812761725086263846808742875610288058456619543262763250703334076813429411780412564976849244972989379034246119722527290394744649271109631844447 : Rat) / (45045 * 2 ^ 507)), ((1361382035401726487877768113794903804908640906183045332153184683971031948056305762745691824662821998613490673482572000908047518951101332745038892412073172897 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G008082P00AtanPositive : QI := ⟨((539496905842355910920860895726638912581654226220127499808181318171881065546037909557215190666065860963620293880361174772969167267558207500001028742228583442815030999319971 : Rat) / (859165191650390625 * 2 ^ 507)), ((539496905842683396486245015727248754708653156941923351820301842605489073948390907518428299992238653466444400427351340338986304384241929839163858022089105699079828161493597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G008082P00AtanValue : QI := ⟨((1647799282867 : Rat) / 1099511627776), ((1647799282869 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3088eb734c49e275 : q11EdgeS002G008082P00AtanSeries.lo = N3.frac (1361382035384556812761725086263846808742875610288058456619543262763250703334076813429411780412564976849244972989379034246119722527290394744649271109631844447) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G008082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_63136d73f5b89190 : q11EdgeS002G008082P00AtanSeries.hi = N3.frac (1361382035401726487877768113794903804908640906183045332153184683971031948056305762745691824662821998613490673482572000908047518951101332745038892412073172897) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G008082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P00AtanSeries_exact : atser q11EdgeS002G008082P00AtanRatio = q11EdgeS002G008082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G008082P00AtanRatio q11EdgeS002G008082P00AtanDown q11EdgeS002G008082P00AtanUp q11EdgeS002G008082P00AtanH0 q11EdgeS002G008082P00AtanP6 q11EdgeS002G008082P00AtanSeries
    q11EdgeS002G008082P00AtanDown_exact q11EdgeS002G008082P00AtanUp_exact q11EdgeS002G008082P00AtanH0_exact q11EdgeS002G008082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P00AtanDown = N3.frac (39723689273) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G008082P00AtanUp = N3.frac (79447378547) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G008082P00AtanH0 = N3.frac (8722629486585808336873694805906300100182639029139893526244448800948209834103734826945962861567244345643482505226224851957) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_142ee136e24256b6
  have hBridge7 : q11EdgeS002G008082P00AtanP6 = N3.frac (15438137799151720474783709647168097410671514816613358080437614203200870723005409405755664852939548509033409623033742731509612321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9e0a80b06884ea0c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (39723689273 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39723689273 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G008082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (39723689273 : Int) * (8722629486585808336873694805906300100182639029139893526244448800948209834103734826945962861567244345643482505226224851957 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (346495023368642172025503560717255910332743923342675522884838754810024115215539640714389856274695128181207910275218154589970293957261 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanH0) = N3.frac (346495023368642172025503560717255910332743923342675522884838754810024115215539640714389856274695128181207910275218154589970293957261) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (39723689273 : Int) * (15438137799151720474783709647168097410671514816613358080437614203200870723005409405755664852939548509033409623033742731509612321 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (613259788887259027123660113906357965940111128847364614568387526469402870603709735932389608377697865625753597441120459860710106052096332633 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanP6) = N3.frac (613259788887259027123660113906357965940111128847364614568387526469402870603709735932389608377697865625753597441120459860710106052096332633) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (613259788887259027123660113906357965940111128847364614568387526469402870603709735932389608377697865625753597441120459860710106052096332633 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (613259788887259027123660113906357965940111128847364614568387526469402870603709735932389608377697865625753597441120459860710106052096332633 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanP6) / (13 : Rat)) = N3.frac (613259788887259027123660113906357965940111128847364614568387526469402870603709735932389608377697865625753597441120459860710106052096332633) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((346495023368642172025503560717255910332743923342675522884838754810024115215539640714389856274695128181207910275218154589970293957261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (613259788887259027123660113906357965940111128847364614568387526469402870603709735932389608377697865625753597441120459860710106052096332633 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1361382035384556812761725086263846808742875610288058456619543262763250703334076813429411780412564976849244972989379034246119722527290394744649271109631844447 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanH0) - ((q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanP6) / (13 : Rat))) = N3.frac (1361382035384556812761725086263846808742875610288058456619543262763250703334076813429411780412564976849244972989379034246119722527290394744649271109631844447) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((346495023368642172025503560717255910332743923342675522884838754810024115215539640714389856274695128181207910275218154589970293957261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (613259788887259027123660113906357965940111128847364614568387526469402870603709735932389608377697865625753597441120459860710106052096332633 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1361382035384561062652062074968904775707464981348762421589666175000029662259635246391305064121034988309231030435587820718549989492077229465684212137216991137 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanH0) + ((q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanP6) / (13 : Rat))) = N3.frac (1361382035384561062652062074968904775707464981348762421589666175000029662259635246391305064121034988309231030435587820718549989492077229465684212137216991137) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((79447378547 : Int) * 549755813888 - (39723689273 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G008082P00AtanUp - q11EdgeS002G008082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1361382035384561062652062074968904775707464981348762421589666175000029662259635246391305064121034988309231030435587820718549989492077229465684212137216991137 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1361382035401726487877768113794903804908640906183045332153184683971031948056305762745691824662821998613490673482572000908047518951101332745038892412073172897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanH0) + ((q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G008082P00AtanUp - q11EdgeS002G008082P00AtanDown)) = N3.frac (1361382035401726487877768113794903804908640906183045332153184683971031948056305762745691824662821998613490673482572000908047518951101332745038892412073172897) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G008082P00AtanSeries.lo = N3.frac (1361382035384556812761725086263846808742875610288058456619543262763250703334076813429411780412564976849244972989379034246119722527290394744649271109631844447) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3088eb734c49e275
  have hBridge52 : q11EdgeS002G008082P00AtanSeries.hi = N3.frac (1361382035401726487877768113794903804908640906183045332153184683971031948056305762745691824662821998613490673482572000908047518951101332745038892412073172897) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_63136d73f5b89190
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1361382035384556812761725086263846808742875610288058456619543262763250703334076813429411780412564976849244972989379034246119722527290394744649271109631844447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1361382035384556812761725086263846808742875610288058456619543262763250703334076813429411780412564976849244972989379034246119722527290394744649271109631844447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanH0) - ((q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanP6) / (13 : Rat))) = q11EdgeS002G008082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1361382035401726487877768113794903804908640906183045332153184683971031948056305762745691824662821998613490673482572000908047518951101332745038892412073172897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1361382035401726487877768113794903804908640906183045332153184683971031948056305762745691824662821998613490673482572000908047518951101332745038892412073172897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanH0) + ((q11EdgeS002G008082P00AtanDown * q11EdgeS002G008082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G008082P00AtanUp - q11EdgeS002G008082P00AtanDown)) = q11EdgeS002G008082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1be765ee863c3a64 : q11EdgeS002G008082P00AtanShifted.lo = N3.frac (1361382035384556812761725086263846808742875610288058456619543262763250703334076813429411780412564976849244972989379034246119722527290394744649271109631844447) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G008082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af7fd254fda25589 : q11EdgeS002G008082P00AtanShifted.hi = N3.frac (1361382035401726487877768113794903804908640906183045332153184683971031948056305762745691824662821998613490673482572000908047518951101332745038892412073172897) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G008082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P00AtanShifted_exact : atanS q11EdgeS002G008082P00AtanReduced = q11EdgeS002G008082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G008082P00AtanReduced q11EdgeS002G008082P00AtanRatio q11EdgeS002G008082P00AtanIndex q11EdgeS002G008082P00AtanSeries q11EdgeS002G008082P00AtanShifted
    q11EdgeS002G008082P00AtanIndex_exact q11EdgeS002G008082P00AtanRatio_exact q11EdgeS002G008082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P00AtanSeries.lo = N3.frac (1361382035384556812761725086263846808742875610288058456619543262763250703334076813429411780412564976849244972989379034246119722527290394744649271109631844447) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3088eb734c49e275
  have hBridge5 : q11EdgeS002G008082P00AtanSeries.hi = N3.frac (1361382035401726487877768113794903804908640906183045332153184683971031948056305762745691824662821998613490673482572000908047518951101332745038892412073172897) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_63136d73f5b89190
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1361382035384556812761725086263846808742875610288058456619543262763250703334076813429411780412564976849244972989379034246119722527290394744649271109631844447 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1361382035384556812761725086263846808742875610288058456619543262763250703334076813429411780412564976849244972989379034246119722527290394744649271109631844447 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G008082P00AtanSeries.lo) = N3.frac (1361382035384556812761725086263846808742875610288058456619543262763250703334076813429411780412564976849244972989379034246119722527290394744649271109631844447) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1361382035401726487877768113794903804908640906183045332153184683971031948056305762745691824662821998613490673482572000908047518951101332745038892412073172897 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1361382035401726487877768113794903804908640906183045332153184683971031948056305762745691824662821998613490673482572000908047518951101332745038892412073172897 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G008082P00AtanSeries.hi) = N3.frac (1361382035401726487877768113794903804908640906183045332153184683971031948056305762745691824662821998613490673482572000908047518951101332745038892412073172897) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G008082P00AtanShifted.lo = N3.frac (1361382035384556812761725086263846808742875610288058456619543262763250703334076813429411780412564976849244972989379034246119722527290394744649271109631844447) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1be765ee863c3a64
  have hBridge17 : q11EdgeS002G008082P00AtanShifted.hi = N3.frac (1361382035401726487877768113794903804908640906183045332153184683971031948056305762745691824662821998613490673482572000908047518951101332745038892412073172897) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af7fd254fda25589
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1361382035384556812761725086263846808742875610288058456619543262763250703334076813429411780412564976849244972989379034246119722527290394744649271109631844447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1361382035384556812761725086263846808742875610288058456619543262763250703334076813429411780412564976849244972989379034246119722527290394744649271109631844447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G008082P00AtanSeries.lo) = q11EdgeS002G008082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1361382035401726487877768113794903804908640906183045332153184683971031948056305762745691824662821998613490673482572000908047518951101332745038892412073172897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1361382035401726487877768113794903804908640906183045332153184683971031948056305762745691824662821998613490673482572000908047518951101332745038892412073172897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G008082P00AtanSeries.hi) = q11EdgeS002G008082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G008082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7b07e5c293819ab8 : q11EdgeS002G008082P00AtanPositive.lo = N3.frac (539496905842355910920860895726638912581654226220127499808181318171881065546037909557215190666065860963620293880361174772969167267558207500001028742228583442815030999319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G008082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73b41cb1ee0bf84b : q11EdgeS002G008082P00AtanPositive.hi = N3.frac (539496905842683396486245015727248754708653156941923351820301842605489073948390907518428299992238653466444400427351340338986304384241929839163858022089105699079828161493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G008082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P00AtanPositive_exact : atanP q11EdgeS002G008082P00AtanMagnitude = q11EdgeS002G008082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G008082P00AtanMagnitude q11EdgeS002G008082P00AtanReduced q11EdgeS002G008082P00AtanShifted q11EdgeS002G008082P00AtanPositive
    q11EdgeS002G008082P00AtanReduced_exact q11EdgeS002G008082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P00AtanMagnitude = N3.frac (1196972441825708095039) (86489601650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (86489601650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86489601649999999999 rfl
  have hInt7 : (1 : Int) * 86489601650000000000 < (1196972441825708095039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1110482840175708095038 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G008082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G008082P00AtanShifted.lo = N3.frac (1361382035384556812761725086263846808742875610288058456619543262763250703334076813429411780412564976849244972989379034246119722527290394744649271109631844447) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1be765ee863c3a64
  have hBridge24 : q11EdgeS002G008082P00AtanShifted.hi = N3.frac (1361382035401726487877768113794903804908640906183045332153184683971031948056305762745691824662821998613490673482572000908047518951101332745038892412073172897) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af7fd254fda25589
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1361382035401726487877768113794903804908640906183045332153184683971031948056305762745691824662821998613490673482572000908047518951101332745038892412073172897 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (539496905842355910920860895726638912581654226220127499808181318171881065546037909557215190666065860963620293880361174772969167267558207500001028742228583442815030999319971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G008082P00AtanShifted.hi) = N3.frac (539496905842355910920860895726638912581654226220127499808181318171881065546037909557215190666065860963620293880361174772969167267558207500001028742228583442815030999319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1361382035384556812761725086263846808742875610288058456619543262763250703334076813429411780412564976849244972989379034246119722527290394744649271109631844447 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (539496905842683396486245015727248754708653156941923351820301842605489073948390907518428299992238653466444400427351340338986304384241929839163858022089105699079828161493597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G008082P00AtanShifted.lo) = N3.frac (539496905842683396486245015727248754708653156941923351820301842605489073948390907518428299992238653466444400427351340338986304384241929839163858022089105699079828161493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G008082P00AtanPositive.lo = N3.frac (539496905842355910920860895726638912581654226220127499808181318171881065546037909557215190666065860963620293880361174772969167267558207500001028742228583442815030999319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7b07e5c293819ab8
  have hBridge46 : q11EdgeS002G008082P00AtanPositive.hi = N3.frac (539496905842683396486245015727248754708653156941923351820301842605489073948390907518428299992238653466444400427351340338986304384241929839163858022089105699079828161493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_73b41cb1ee0bf84b
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (539496905842355910920860895726638912581654226220127499808181318171881065546037909557215190666065860963620293880361174772969167267558207500001028742228583442815030999319971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (539496905842355910920860895726638912581654226220127499808181318171881065546037909557215190666065860963620293880361174772969167267558207500001028742228583442815030999319971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G008082P00AtanShifted.hi) = q11EdgeS002G008082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (539496905842683396486245015727248754708653156941923351820301842605489073948390907518428299992238653466444400427351340338986304384241929839163858022089105699079828161493597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (539496905842683396486245015727248754708653156941923351820301842605489073948390907518428299992238653466444400427351340338986304384241929839163858022089105699079828161493597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G008082P00AtanShifted.lo) = q11EdgeS002G008082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G008082P00AtanValue_exact : atanI q11EdgeS002G008082P00AtanArgument = q11EdgeS002G008082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G008082P00AtanArgument q11EdgeS002G008082P00AtanMagnitude q11EdgeS002G008082P00AtanPositive q11EdgeS002G008082P00AtanValue
    q11EdgeS002G008082P00AtanMagnitude_exact q11EdgeS002G008082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P00AtanArgument = N3.frac (1196972441825708095039) (86489601650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (86489601650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86489601649999999999 rfl
  have hInt7 : (0 : Int) * 86489601650000000000 ≤ (1196972441825708095039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1196972441825708095039 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G008082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G008082P00AtanPositive.lo = N3.frac (539496905842355910920860895726638912581654226220127499808181318171881065546037909557215190666065860963620293880361174772969167267558207500001028742228583442815030999319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7b07e5c293819ab8
  have hBridge10 : q11EdgeS002G008082P00AtanPositive.hi = N3.frac (539496905842683396486245015727248754708653156941923351820301842605489073948390907518428299992238653466444400427351340338986304384241929839163858022089105699079828161493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_73b41cb1ee0bf84b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1647799282867 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (539496905842355910920860895726638912581654226220127499808181318171881065546037909557215190666065860963620293880361174772969167267558207500001028742228583442815030999319971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 45868725151681842237677867875062312138655184862661788533236889215578454673290897717817992272061618124074564482174160972716461060882275358433338964798545742201263275114496 rfl
  have hInt13 : (539496905842355910920860895726638912581654226220127499808181318171881065546037909557215190666065860963620293880361174772969167267558207500001028742228583442815030999319971 : Int) * 1099511627776 < ((1647799282867 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 314116333277716865122537292997982619042005559678377892722316967415013212463058138719479130063925571228615110045477068027796701344169989119318573938676654257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G008082P00AtanPositive.lo) = N3.frac (1647799282867) 1099511627776 := root129_rdn_cert (1647799282867 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1647799282869 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (539496905842683396486245015727248754708653156941923351820301842605489073948390907518428299992238653466444400427351340338986304384241929839163858022089105699079828161493597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 45957853790920595449308336744989816691206288133064808772804791765616724423977008131014474959696895265400464909769752248510094751566785493718106288506687210190240871350271 rfl
  have hInt17 : (539496905842683396486245015727248754708653156941923351820301842605489073948390907518428299992238653466444400427351340338986304384241929839163858022089105699079828161493597 : Int) * 1099511627776 ≤ (1647799282869 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 314027204638478111910906824128055114489454456407974872482749064864974942712372028306282647376290294087289209617881476752003067653485478984033806614968512789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G008082P00AtanPositive.hi) = N3.frac (1647799282869) 1099511627776 := root129_rup_cert (1647799282869 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G008082P00AtanValue.lo = N3.frac (1647799282867) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G008082P00AtanValue.hi = N3.frac (1647799282869) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1647799282867 : Int) * 1099511627776 = (1647799282867 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G008082P00AtanPositive.lo) = q11EdgeS002G008082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1647799282869 : Int) * 1099511627776 = (1647799282869 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G008082P00AtanPositive.hi) = q11EdgeS002G008082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G008082P00 : EV := ⟨⟨((-297436261179 : Rat) / 1099511627776), ((-37179532647 : Rat) / 137438953472)⟩, ⟨((841758348821 : Rat) / 1099511627776), ((420879174411 : Rat) / 549755813888)⟩, ⟨((1647799282867 : Rat) / 1099511627776), ((1647799282869 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G008082P00AtU_exact : edge q11EdgeS002G008082P00U q11EdgeS002G008082Y = q11EdgeS002G008082P00 := by
  refine q11Edge082_exact q11EdgeS002G008082P00U q11EdgeS002G008082Y q11EdgeS002G008082P00LogArgument q11EdgeS002G008082P00AtanArgument q11EdgeS002G008082P00LogValue q11EdgeS002G008082P00AtanValue q11EdgeS002G008082P00
    q11EdgeS002G008082P00LogArgument_exact q11EdgeS002G008082P00AtanArgument_exact q11EdgeS002G008082P00LogValue_exact q11EdgeS002G008082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P00U = N3.frac (10772751976431372855351) (5023108504669233245000) := rfl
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
  have hInt18 : (0 : Int) * 5023108504669233245000 ≤ (10772751976431372855351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10772751976431372855351 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G008082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1004621700933846649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1004621700933846648 rfl
  have hInt22 : (0 : Int) * 1004621700933846649 ≤ (155681282970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155681282970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G008082P00LogValue.lo = N3.frac (841758348821) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G008082P00LogValue.hi = N3.frac (420879174411) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (841758348821 : Int) * (1099511627776 : Int) = (841758348821 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P00LogValue.lo) = N3.frac (841758348821) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (420879174411 : Int) * (549755813888 : Int) = (420879174411 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P00LogValue.hi) = N3.frac (420879174411) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G008082P00AtanValue.lo = N3.frac (1647799282867) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G008082P00AtanValue.hi = N3.frac (1647799282869) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((841758348821 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-257753278955 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P00LogValue.lo) - (1 : Rat)) = N3.frac (-257753278955) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1104593241692867588335152922624000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10772751976431372855351 : Int) * (-257753278955 : Int) * (1104593241692867588335152922624000 : Int) = (-555342429058828646599780233487641 : Int) * 5023108504669233245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P00LogValue.lo) - (1 : Rat))) = N3.frac (-555342429058828646599780233487641) (1104593241692867588335152922624000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (155681282970000000 : Int) * (1647799282867 : Int) * (8629634700725528033868382208 : Int) = (2004152394013910155273359375 : Int) * 1004621700933846649 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G008082Y * q11EdgeS002G008082P00AtanValue.lo) = N3.frac (2004152394013910155273359375) (8629634700725528033868382208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1104593241692867588335152922624000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1104593241692867588335152922624000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-555342429058828646599780233487641 : Int) * 8629634700725528033868382208 + (2004152394013910155273359375 : Int) * 1104593241692867588335152922624000) * (1104593241692867588335152922624000 : Int) = (-298810922625048146724790233487641 : Int) * 1104593241692867588335152922624000 * 8629634700725528033868382208 := rfl
  have hBridge57 : ((q11EdgeS002G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P00AtanValue.lo)) = N3.frac (-298810922625048146724790233487641) (1104593241692867588335152922624000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((420879174411 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-128876639477 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P00LogValue.hi) - (1 : Rat)) = N3.frac (-128876639477) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2761483104232168970837882306560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10772751976431372855351 : Int) * (-128876639477 : Int) * (2761483104232168970837882306560000 : Int) = (-1388356072641685240511234897291427 : Int) * 5023108504669233245000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1388356072641685240511234897291427) (2761483104232168970837882306560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (155681282970000000 : Int) * (1647799282869 : Int) * (8629634700725528033868382208 : Int) = (2004152394016342675319765625 : Int) * 1004621700933846649 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G008082Y * q11EdgeS002G008082P00AtanValue.hi) = N3.frac (2004152394016342675319765625) (8629634700725528033868382208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2761483104232168970837882306560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2761483104232168970837882306560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1388356072641685240511234897291427 : Int) * 8629634700725528033868382208 + (2004152394016342675319765625 : Int) * 2761483104232168970837882306560000) * (2761483104232168970837882306560000 : Int) = (-747027306556455584408909897291427 : Int) * 2761483104232168970837882306560000 * 8629634700725528033868382208 := rfl
  have hBridge77 : ((q11EdgeS002G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P00AtanValue.hi)) = N3.frac (-747027306556455584408909897291427) (2761483104232168970837882306560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1104593241692867588335152922624000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-297436261179 : Int) * 1104593241692867588335152922624000 ≤ (-298810922625048146724790233487641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2961389772205766353980525379584 rfl
  have hInt80 : (-298810922625048146724790233487641 : Int) * 1099511627776 < ((-297436261179 : Int)+1) * 1104593241692867588335152922624000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1101631851920661821981172397244415 rfl
  have hBridge81 : (rdn ((q11EdgeS002G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P00AtanValue.lo))) = N3.frac (-297436261179) 1099511627776 := root129_rdn_cert (-297436261179 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2761483104232168970837882306560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-297436261176 : Int)-1) * 2761483104232168970837882306560000 < (-747027306556455584408909897291427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1262687200845770290953466201243647 rfl
  have hInt84 : (-747027306556455584408909897291427 : Int) * 1099511627776 ≤ (-297436261176 : Int) * 2761483104232168970837882306560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1498795903386398679884416105316352 rfl
  have hBridge85 : (rup ((q11EdgeS002G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P00AtanValue.hi))) = N3.frac (-297436261176) 1099511627776 := root129_rup_cert (-297436261176 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G008082P00.g.lo = N3.frac (-297436261179) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-297436261179 : Int) * 1099511627776 = (-297436261179 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P00AtanValue.lo))) = q11EdgeS002G008082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G008082P00.g.hi = N3.frac (-37179532647) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-297436261176 : Int) * 137438953472 = (-37179532647 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P00AtanValue.hi))) = q11EdgeS002G008082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G008082P00.l.lo = N3.frac (841758348821) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (841758348821 : Int) * 1099511627776 = (841758348821 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P00LogValue.lo) = q11EdgeS002G008082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G008082P00.l.hi = N3.frac (420879174411) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (420879174411 : Int) * 549755813888 = (420879174411 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P00LogValue.hi) = q11EdgeS002G008082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G008082P00.a.lo = N3.frac (1647799282867) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1647799282867 : Int) * 1099511627776 = (1647799282867 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G008082P00AtanValue.lo = q11EdgeS002G008082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G008082P00.a.hi = N3.frac (1647799282869) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1647799282869 : Int) * 1099511627776 = (1647799282869 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G008082P00AtanValue.hi = q11EdgeS002G008082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G008082P00_exact : edge (q11EdgeS002G008082X - pinnedEdge 0) q11EdgeS002G008082Y = q11EdgeS002G008082P00 := by
  rw [q11EdgeS002G008082P00U_exact]
  exact q11EdgeS002G008082P00AtU_exact

end Li2Lean.P0.Q11Data
end
