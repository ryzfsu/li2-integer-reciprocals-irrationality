/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G009.Coordinates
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
def q11EdgeS002G009082P03U : Rat := ((138885592013082053559 : Rat) / 78494302098707361250)
def q11EdgeS002G009082P03LogArgument : Rat := ((19440509007561099719775124606320544566481 : Rat) / 6161355461963134856904338164938001562500)
def q11EdgeS002G009082P03AtanArgument : Rat := ((138885592013082053559 : Rat) / 12300460915625000000)
theorem q11EdgeS002G009082P03U_exact : q11EdgeS002G009082X - pinnedEdge 3 = q11EdgeS002G009082P03U := by
  have hBridge1 : q11EdgeS002G009082X = N3.frac (751778123299096617361) (313977208394829445000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78494302098707361250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751778123299096617361 : Int) * 32 - (20 : Int) * 313977208394829445000) * (78494302098707361250 : Int) = (138885592013082053559 : Int) * 313977208394829445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G009082X - pinnedEdge 3) = N3.frac (138885592013082053559) (78494302098707361250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G009082P03U = N3.frac (138885592013082053559) (78494302098707361250) := rfl
  have hInt9 : (78494302098707361250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78494302098707361250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (138885592013082053559 : Int) * 78494302098707361250 = (138885592013082053559 : Int) * 78494302098707361250 := rfl
  have hBridge12 : (q11EdgeS002G009082X - pinnedEdge 3) = q11EdgeS002G009082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G009082P03LogArgument_exact : q11EdgeS002G009082P03U ^ 2 + q11EdgeS002G009082Y ^ 2 = q11EdgeS002G009082P03LogArgument := by
  have hBridge1 : q11EdgeS002G009082P03U = N3.frac (138885592013082053559) (78494302098707361250) := rfl
  have hInt2 : (78494302098707361250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78494302098707361250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6161355461963134856904338164938001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138885592013082053559 : Int) * (138885592013082053559 : Int) * (6161355461963134856904338164938001562500 : Int) = (19289207668824281506405983981320544566481 : Int) * 78494302098707361250 * 78494302098707361250 := rfl
  have hBridge6 : (q11EdgeS002G009082P03U * q11EdgeS002G009082P03U) = N3.frac (19289207668824281506405983981320544566481) (6161355461963134856904338164938001562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P03U ^ 2) = (q11EdgeS002G009082P03U * q11EdgeS002G009082P03U) := pow_two q11EdgeS002G009082P03U
  have hBridge8 : (q11EdgeS002G009082P03U ^ 2) = N3.frac (19289207668824281506405983981320544566481) (6161355461963134856904338164938001562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
  have hInt10 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3943267495656406308418776425560321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9840368732500000 : Int) * (9840368732500000 : Int) * (3943267495656406308418776425560321 : Int) = (96832856791563656556250000000000 : Int) * 62795441678965889 * 62795441678965889 := rfl
  have hBridge14 : (q11EdgeS002G009082Y * q11EdgeS002G009082Y) = N3.frac (96832856791563656556250000000000) (3943267495656406308418776425560321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G009082Y ^ 2) = (q11EdgeS002G009082Y * q11EdgeS002G009082Y) := pow_two q11EdgeS002G009082Y
  have hBridge16 : (q11EdgeS002G009082Y ^ 2) = N3.frac (96832856791563656556250000000000) (3943267495656406308418776425560321) := hBridge15.trans hBridge14
  have hInt17 : (6161355461963134856904338164938001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3943267495656406308418776425560321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6161355461963134856904338164938001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((19289207668824281506405983981320544566481 : Int) * 3943267495656406308418776425560321 + (96832856791563656556250000000000 : Int) * 6161355461963134856904338164938001562500) * (6161355461963134856904338164938001562500 : Int) = (19440509007561099719775124606320544566481 : Int) * 6161355461963134856904338164938001562500 * 3943267495656406308418776425560321 := rfl
  have hBridge21 : ((q11EdgeS002G009082P03U ^ 2) + (q11EdgeS002G009082Y ^ 2)) = N3.frac (19440509007561099719775124606320544566481) (6161355461963134856904338164938001562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G009082P03LogArgument = N3.frac (19440509007561099719775124606320544566481) (6161355461963134856904338164938001562500) := rfl
  have hInt23 : (6161355461963134856904338164938001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6161355461963134856904338164938001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19440509007561099719775124606320544566481 : Int) * 6161355461963134856904338164938001562500 = (19440509007561099719775124606320544566481 : Int) * 6161355461963134856904338164938001562500 := rfl
  have hBridge26 : ((q11EdgeS002G009082P03U ^ 2) + (q11EdgeS002G009082Y ^ 2)) = q11EdgeS002G009082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G009082P03AtanArgument_exact : q11EdgeS002G009082P03U / q11EdgeS002G009082Y = q11EdgeS002G009082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G009082P03U = N3.frac (138885592013082053559) (78494302098707361250) := rfl
  have hBridge2 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
  have hInt3 : (78494302098707361250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12300460915625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (9840368732500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138885592013082053559 : Int) * 62795441678965889 * (12300460915625000000 : Int) = (138885592013082053559 : Int) * 78494302098707361250 * (9840368732500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G009082P03U / q11EdgeS002G009082Y) = N3.frac (138885592013082053559) (12300460915625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G009082P03AtanArgument = N3.frac (138885592013082053559) (12300460915625000000) := rfl
  have hInt10 : (12300460915625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12300460915625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (138885592013082053559 : Int) * 12300460915625000000 = (138885592013082053559 : Int) * 12300460915625000000 := rfl
  have hBridge13 : (q11EdgeS002G009082P03U / q11EdgeS002G009082Y) = q11EdgeS002G009082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G009082P03LogK : Int := 2
def q11EdgeS002G009082P03LogDown : Rat := ((216825926491 : Rat) / 274877906944)
def q11EdgeS002G009082P03LogUp : Rat := ((867303705965 : Rat) / 1099511627776)
def q11EdgeS002G009082P03LogY : Rat := ((-58051980453 : Rat) / 491703833435)
theorem q11EdgeS002G009082P03LogK_exact : logRed q11EdgeS002G009082P03LogArgument = q11EdgeS002G009082P03LogK := by
  have hBridge1 : q11EdgeS002G009082P03LogArgument = N3.frac (19440509007561099719775124606320544566481) (6161355461963134856904338164938001562500) := rfl
  have hInt2 : (6161355461963134856904338164938001562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (806869643440742729067903264443768029421 : Int) * 19440509007561099719775124606320544566481 + (-2545861323547059679128485732625883409983 : Int) * 6161355461963134856904338164938001562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G009082P03LogArgument.num = (19440509007561099719775124606320544566481 : Int) ∧ q11EdgeS002G009082P03LogArgument.den = (6161355461963134856904338164938001562500 : Nat) := N3.canonical hInt2 (806869643440742729067903264443768029421) (-2545861323547059679128485732625883409983) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 19440509007561099719775124606320544566481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (19440509007561099719775124606320544566481 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 19440509007561099719775124606320544566481 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6161355461963134856904338164938001562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6161355461963134856904338164938001562500 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6161355461963134856904338164938001562500 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6161355461963134856904338164938001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12322710923926269713808676329876003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19440509007561099719775124606320544566481 : Int) * 1 * (12322710923926269713808676329876003125000 : Int) = (19440509007561099719775124606320544566481 : Int) * 6161355461963134856904338164938001562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G009082P03LogArgument / pow2z (1 : Int)) = N3.frac (19440509007561099719775124606320544566481) (12322710923926269713808676329876003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12322710923926269713808676329876003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12322710923926269713808676329876003124999 rfl
  have hInt41 : (4 : Int) * 12322710923926269713808676329876003125000 < (19440509007561099719775124606320544566481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9030683326978220304090668499457621199442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G009082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G009082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G009082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 19440509007561099719775124606320544566481 : Int) - (Nat.log2 6161355461963134856904338164938001562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G009082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G009082P03LogDown_exact : rdn (q11EdgeS002G009082P03LogArgument / pow2z q11EdgeS002G009082P03LogK) = q11EdgeS002G009082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G009082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G009082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G009082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P03LogArgument = N3.frac (19440509007561099719775124606320544566481) (6161355461963134856904338164938001562500) := rfl
  have hInt10 : (6161355461963134856904338164938001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24645421847852539427617352659752006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19440509007561099719775124606320544566481 : Int) * 1 * (24645421847852539427617352659752006250000 : Int) = (19440509007561099719775124606320544566481 : Int) * 6161355461963134856904338164938001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P03LogArgument / pow2z q11EdgeS002G009082P03LogK) = N3.frac (19440509007561099719775124606320544566481) (24645421847852539427617352659752006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24645421847852539427617352659752006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (867303705964 : Int) * 24645421847852539427617352659752006250000 ≤ (19440509007561099719775124606320544566481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8854644105647420251085768513186283176256 rfl
  have hInt18 : (19440509007561099719775124606320544566481 : Int) * 1099511627776 < ((867303705964 : Int)+1) * 24645421847852539427617352659752006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15790777742205119176531584146565723073743 rfl
  have hBridge19 : (rdn (q11EdgeS002G009082P03LogArgument / pow2z q11EdgeS002G009082P03LogK)) = N3.frac (867303705964) 1099511627776 := root129_rdn_cert (867303705964 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G009082P03LogDown = N3.frac (216825926491) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (867303705964 : Int) * 274877906944 = (216825926491 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G009082P03LogArgument / pow2z q11EdgeS002G009082P03LogK)) = q11EdgeS002G009082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G009082P03LogUp_exact : rup (q11EdgeS002G009082P03LogArgument / pow2z q11EdgeS002G009082P03LogK) = q11EdgeS002G009082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G009082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G009082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G009082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P03LogArgument = N3.frac (19440509007561099719775124606320544566481) (6161355461963134856904338164938001562500) := rfl
  have hInt10 : (6161355461963134856904338164938001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24645421847852539427617352659752006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19440509007561099719775124606320544566481 : Int) * 1 * (24645421847852539427617352659752006250000 : Int) = (19440509007561099719775124606320544566481 : Int) * 6161355461963134856904338164938001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P03LogArgument / pow2z q11EdgeS002G009082P03LogK) = N3.frac (19440509007561099719775124606320544566481) (24645421847852539427617352659752006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24645421847852539427617352659752006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((867303705965 : Int)-1) * 24645421847852539427617352659752006250000 < (19440509007561099719775124606320544566481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8854644105647420251085768513186283176255 rfl
  have hInt18 : (19440509007561099719775124606320544566481 : Int) * 1099511627776 ≤ (867303705965 : Int) * 24645421847852539427617352659752006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15790777742205119176531584146565723073744 rfl
  have hBridge19 : (rup (q11EdgeS002G009082P03LogArgument / pow2z q11EdgeS002G009082P03LogK)) = N3.frac (867303705965) 1099511627776 := root129_rup_cert (867303705965 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G009082P03LogUp = N3.frac (867303705965) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (867303705965 : Int) * 1099511627776 = (867303705965 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G009082P03LogArgument / pow2z q11EdgeS002G009082P03LogK)) = q11EdgeS002G009082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G009082P03LogY_exact : logCoordinate q11EdgeS002G009082P03LogDown = q11EdgeS002G009082P03LogY := by
  have hBridge1 : q11EdgeS002G009082P03LogDown = N3.frac (216825926491) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((216825926491 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-58051980453 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G009082P03LogDown - (1 : Rat)) = N3.frac (-58051980453) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((216825926491 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (491703833435 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G009082P03LogDown + (1 : Rat)) = N3.frac (491703833435) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-58051980453 : Int) * 274877906944 * (491703833435 : Int) = (-58051980453 : Int) * 274877906944 * (491703833435 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G009082P03LogDown - (1 : Rat)) / (q11EdgeS002G009082P03LogDown + (1 : Rat))) = N3.frac (-58051980453) (491703833435) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G009082P03LogDown = ((q11EdgeS002G009082P03LogDown - (1 : Rat)) / (q11EdgeS002G009082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G009082P03LogDown = N3.frac (-58051980453) (491703833435) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G009082P03LogY = N3.frac (-58051980453) (491703833435) := rfl
  have hInt23 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-58051980453 : Int) * 491703833435 = (-58051980453 : Int) * 491703833435 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G009082P03LogDown = q11EdgeS002G009082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G009082P03LogH0 : Rat := ((63908233767757562848272259573696929258657633192435872654374767562089044184643259877580591856558060323308236259551662268 : Rat) / 63610186191999085945832444735643996304103816932647074288161046881754464414666127583539606231680907646930613431376953125)
def q11EdgeS002G009082P03LogH1 : Rat := ((265321697832258590484920434960550605885447499756177613188145064525153889332097270839429246869581 : Rat) / 789297510819769413152756616456937182255416111590646719483137162493383370780781823537589590234375)
def q11EdgeS002G009082P03LogH2 : Rat := ((219832459794673540493909707581872310655978097911837012792322935703285728 : Rat) / 1088208941717933027392749203617677854288698980778837685384153329720203125)
def q11EdgeS002G009082P03LogH3 : Rat := ((650044619348562880615809175528213734905578272967 : Rat) / 4500959465607388501059499362155303134547581248125)
def q11EdgeS002G009082P03LogH4 : Rat := ((2689829549872055909658356 : Rat) / 23935493321652748166023275)
def q11EdgeS002G009082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G009082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G009082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G009082P03LogP1 : Rat := ((3370032434515494085209 : Rat) / 241772659814674223899225)
def q11EdgeS002G009082P03LogP2 : Rat := ((11357118609686427929644713489297463752573681 : Rat) / 58454019033862188325448043664354586162955600625)
def q11EdgeS002G009082P03LogP3 : Rat := ((38273858077282776160816569647504874112660954433986360006464784329 : Rat) / 14132583658674454901204535111917894211541545204919969940053939347015625)
def q11EdgeS002G009082P03LogP4 : Rat := ((128984143114485781708481819958143423573644347158005009446107403898261234109751333889761 : Rat) / 3416872341211123000661284053926134988118684465760375409017909794343650955760960275054500390625)
def q11EdgeS002G009082P03LogP5 : Rat := ((434680745834005422450696250356542960762512220308347802948388137510538935113225166266371601878243866346645049 : Rat) / 826106314181806310984836944618753198754595025099312653093000608853954083307352306279735145865985813596501473134765625)
def q11EdgeS002G009082P03LogP6 : Rat := ((1464888212119984007222384592594301096366728107406465194997244074018452564138452839615483997748337303479636170297298316420483980241 : Rat) / 199729920869432241594097324290114884761970722635395174113188076428777659619301517131825334899527376028063005619303116873781472013593994140625)
theorem q11EdgeS002G009082P03LogH6_exact : hsum (q11EdgeS002G009082P03LogY ^ 2) 6 0 = q11EdgeS002G009082P03LogH6 := by
  have hBridge1 : q11EdgeS002G009082P03LogY = N3.frac (-58051980453) (491703833435) := rfl
  have hInt2 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58051980453 : Int) * (-58051980453 : Int) * (241772659814674223899225 : Int) = (3370032434515494085209 : Int) * 491703833435 * 491703833435 := rfl
  have hBridge6 : (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogY) = N3.frac (3370032434515494085209) (241772659814674223899225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P03LogY ^ 2) = (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogY) := pow_two q11EdgeS002G009082P03LogY
  have hBridge8 : (q11EdgeS002G009082P03LogY ^ 2) = N3.frac (3370032434515494085209) (241772659814674223899225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G009082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G009082P03LogH5_exact : hsum (q11EdgeS002G009082P03LogY ^ 2) 5 1 = q11EdgeS002G009082P03LogH5 := by
  have hBridge1 : q11EdgeS002G009082P03LogY = N3.frac (-58051980453) (491703833435) := rfl
  have hInt2 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58051980453 : Int) * (-58051980453 : Int) * (241772659814674223899225 : Int) = (3370032434515494085209 : Int) * 491703833435 * 491703833435 := rfl
  have hBridge6 : (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogY) = N3.frac (3370032434515494085209) (241772659814674223899225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P03LogY ^ 2) = (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogY) := pow_two q11EdgeS002G009082P03LogY
  have hBridge8 : (q11EdgeS002G009082P03LogY ^ 2) = N3.frac (3370032434515494085209) (241772659814674223899225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3370032434515494085209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 241772659814674223899225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G009082P03LogY ^ 2) * q11EdgeS002G009082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G009082P03LogY ^ 2) * q11EdgeS002G009082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G009082P03LogY ^ 2) * q11EdgeS002G009082P03LogH6)) = q11EdgeS002G009082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P03LogY ^ 2) 5 0 q11EdgeS002G009082P03LogH6 q11EdgeS002G009082P03LogH5 q11EdgeS002G009082P03LogH6_exact hBridge32
theorem q11EdgeS002G009082P03LogH4_exact : hsum (q11EdgeS002G009082P03LogY ^ 2) 4 2 = q11EdgeS002G009082P03LogH4 := by
  have hBridge1 : q11EdgeS002G009082P03LogY = N3.frac (-58051980453) (491703833435) := rfl
  have hInt2 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58051980453 : Int) * (-58051980453 : Int) * (241772659814674223899225 : Int) = (3370032434515494085209 : Int) * 491703833435 * 491703833435 := rfl
  have hBridge6 : (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogY) = N3.frac (3370032434515494085209) (241772659814674223899225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P03LogY ^ 2) = (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogY) := pow_two q11EdgeS002G009082P03LogY
  have hBridge8 : (q11EdgeS002G009082P03LogY ^ 2) = N3.frac (3370032434515494085209) (241772659814674223899225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P03LogH4 = N3.frac (2689829549872055909658356) (23935493321652748166023275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2659499257961416462891475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3370032434515494085209 : Int) * (1 : Int) * (2659499257961416462891475 : Int) = (3370032434515494085209 : Int) * 241772659814674223899225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G009082P03LogY ^ 2) * q11EdgeS002G009082P03LogH5) = N3.frac (3370032434515494085209) (2659499257961416462891475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2659499257961416462891475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23935493321652748166023275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2659499257961416462891475 + (3370032434515494085209 : Int) * 9) * (23935493321652748166023275 : Int) = (2689829549872055909658356 : Int) * 9 * 2659499257961416462891475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G009082P03LogY ^ 2) * q11EdgeS002G009082P03LogH5)) = N3.frac (2689829549872055909658356) (23935493321652748166023275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23935493321652748166023275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23935493321652748166023275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2689829549872055909658356 : Int) * 23935493321652748166023275 = (2689829549872055909658356 : Int) * 23935493321652748166023275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G009082P03LogY ^ 2) * q11EdgeS002G009082P03LogH5)) = q11EdgeS002G009082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P03LogY ^ 2) 4 1 q11EdgeS002G009082P03LogH5 q11EdgeS002G009082P03LogH4 q11EdgeS002G009082P03LogH5_exact hBridge32
theorem q11EdgeS002G009082P03LogH3_exact : hsum (q11EdgeS002G009082P03LogY ^ 2) 3 3 = q11EdgeS002G009082P03LogH3 := by
  have hBridge1 : q11EdgeS002G009082P03LogY = N3.frac (-58051980453) (491703833435) := rfl
  have hInt2 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58051980453 : Int) * (-58051980453 : Int) * (241772659814674223899225 : Int) = (3370032434515494085209 : Int) * 491703833435 * 491703833435 := rfl
  have hBridge6 : (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogY) = N3.frac (3370032434515494085209) (241772659814674223899225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P03LogY ^ 2) = (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogY) := pow_two q11EdgeS002G009082P03LogY
  have hBridge8 : (q11EdgeS002G009082P03LogY ^ 2) = N3.frac (3370032434515494085209) (241772659814674223899225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P03LogH3 = N3.frac (650044619348562880615809175528213734905578272967) (4500959465607388501059499362155303134547581248125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P03LogH4 = N3.frac (2689829549872055909658356) (23935493321652748166023275) := rfl
  have hInt19 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23935493321652748166023275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (642994209372484071579928480307900447792511606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3370032434515494085209 : Int) * (2689829549872055909658356 : Int) * (642994209372484071579928480307900447792511606875 : Int) = (1007201425154115576554385031473326730438095156 : Int) * 241772659814674223899225 * 23935493321652748166023275 := rfl
  have hBridge23 : ((q11EdgeS002G009082P03LogY ^ 2) * q11EdgeS002G009082P03LogH4) = N3.frac (1007201425154115576554385031473326730438095156) (642994209372484071579928480307900447792511606875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (642994209372484071579928480307900447792511606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4500959465607388501059499362155303134547581248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 642994209372484071579928480307900447792511606875 + (1007201425154115576554385031473326730438095156 : Int) * 7) * (4500959465607388501059499362155303134547581248125 : Int) = (650044619348562880615809175528213734905578272967 : Int) * 7 * 642994209372484071579928480307900447792511606875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G009082P03LogY ^ 2) * q11EdgeS002G009082P03LogH4)) = N3.frac (650044619348562880615809175528213734905578272967) (4500959465607388501059499362155303134547581248125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4500959465607388501059499362155303134547581248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4500959465607388501059499362155303134547581248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (650044619348562880615809175528213734905578272967 : Int) * 4500959465607388501059499362155303134547581248125 = (650044619348562880615809175528213734905578272967 : Int) * 4500959465607388501059499362155303134547581248125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G009082P03LogY ^ 2) * q11EdgeS002G009082P03LogH4)) = q11EdgeS002G009082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P03LogY ^ 2) 3 2 q11EdgeS002G009082P03LogH4 q11EdgeS002G009082P03LogH3 q11EdgeS002G009082P03LogH4_exact hBridge32
theorem q11EdgeS002G009082P03LogH2_exact : hsum (q11EdgeS002G009082P03LogY ^ 2) 2 4 = q11EdgeS002G009082P03LogH2 := by
  have hBridge1 : q11EdgeS002G009082P03LogY = N3.frac (-58051980453) (491703833435) := rfl
  have hInt2 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58051980453 : Int) * (-58051980453 : Int) * (241772659814674223899225 : Int) = (3370032434515494085209 : Int) * 491703833435 * 491703833435 := rfl
  have hBridge6 : (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogY) = N3.frac (3370032434515494085209) (241772659814674223899225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P03LogY ^ 2) = (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogY) := pow_two q11EdgeS002G009082P03LogY
  have hBridge8 : (q11EdgeS002G009082P03LogY ^ 2) = N3.frac (3370032434515494085209) (241772659814674223899225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P03LogH2 = N3.frac (219832459794673540493909707581872310655978097911837012792322935703285728) (1088208941717933027392749203617677854288698980778837685384153329720203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P03LogH3 = N3.frac (650044619348562880615809175528213734905578272967) (4500959465607388501059499362155303134547581248125) := rfl
  have hInt19 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4500959465607388501059499362155303134547581248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1088208941717933027392749203617677854288698980778837685384153329720203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3370032434515494085209 : Int) * (650044619348562880615809175528213734905578272967 : Int) * (1088208941717933027392749203617677854288698980778837685384153329720203125 : Int) = (2190671451086935015359866858336739798238301756069475715492269759245103 : Int) * 241772659814674223899225 * 4500959465607388501059499362155303134547581248125 := rfl
  have hBridge23 : ((q11EdgeS002G009082P03LogY ^ 2) * q11EdgeS002G009082P03LogH3) = N3.frac (2190671451086935015359866858336739798238301756069475715492269759245103) (1088208941717933027392749203617677854288698980778837685384153329720203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1088208941717933027392749203617677854288698980778837685384153329720203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1088208941717933027392749203617677854288698980778837685384153329720203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1088208941717933027392749203617677854288698980778837685384153329720203125 + (2190671451086935015359866858336739798238301756069475715492269759245103 : Int) * 5) * (1088208941717933027392749203617677854288698980778837685384153329720203125 : Int) = (219832459794673540493909707581872310655978097911837012792322935703285728 : Int) * 5 * 1088208941717933027392749203617677854288698980778837685384153329720203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G009082P03LogY ^ 2) * q11EdgeS002G009082P03LogH3)) = N3.frac (219832459794673540493909707581872310655978097911837012792322935703285728) (1088208941717933027392749203617677854288698980778837685384153329720203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1088208941717933027392749203617677854288698980778837685384153329720203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1088208941717933027392749203617677854288698980778837685384153329720203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (219832459794673540493909707581872310655978097911837012792322935703285728 : Int) * 1088208941717933027392749203617677854288698980778837685384153329720203125 = (219832459794673540493909707581872310655978097911837012792322935703285728 : Int) * 1088208941717933027392749203617677854288698980778837685384153329720203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G009082P03LogY ^ 2) * q11EdgeS002G009082P03LogH3)) = q11EdgeS002G009082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P03LogY ^ 2) 2 3 q11EdgeS002G009082P03LogH3 q11EdgeS002G009082P03LogH2 q11EdgeS002G009082P03LogH3_exact hBridge32
theorem q11EdgeS002G009082P03LogH1_exact : hsum (q11EdgeS002G009082P03LogY ^ 2) 1 5 = q11EdgeS002G009082P03LogH1 := by
  have hBridge1 : q11EdgeS002G009082P03LogY = N3.frac (-58051980453) (491703833435) := rfl
  have hInt2 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58051980453 : Int) * (-58051980453 : Int) * (241772659814674223899225 : Int) = (3370032434515494085209 : Int) * 491703833435 * 491703833435 := rfl
  have hBridge6 : (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogY) = N3.frac (3370032434515494085209) (241772659814674223899225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P03LogY ^ 2) = (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogY) := pow_two q11EdgeS002G009082P03LogY
  have hBridge8 : (q11EdgeS002G009082P03LogY ^ 2) = N3.frac (3370032434515494085209) (241772659814674223899225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P03LogH1 = N3.frac (265321697832258590484920434960550605885447499756177613188145064525153889332097270839429246869581) (789297510819769413152756616456937182255416111590646719483137162493383370780781823537589590234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P03LogH2 = N3.frac (219832459794673540493909707581872310655978097911837012792322935703285728) (1088208941717933027392749203617677854288698980778837685384153329720203125) := rfl
  have hInt19 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1088208941717933027392749203617677854288698980778837685384153329720203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (263099170273256471050918872152312394085138703863548906494379054164461123593593941179196530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3370032434515494085209 : Int) * (219832459794673540493909707581872310655978097911837012792322935703285728 : Int) * (263099170273256471050918872152312394085138703863548906494379054164461123593593941179196530078125 : Int) = (740842519667373144667187602746070600102931964209568897922003453564255246167776553410905597152 : Int) * 241772659814674223899225 * 1088208941717933027392749203617677854288698980778837685384153329720203125 := rfl
  have hBridge23 : ((q11EdgeS002G009082P03LogY ^ 2) * q11EdgeS002G009082P03LogH2) = N3.frac (740842519667373144667187602746070600102931964209568897922003453564255246167776553410905597152) (263099170273256471050918872152312394085138703863548906494379054164461123593593941179196530078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (263099170273256471050918872152312394085138703863548906494379054164461123593593941179196530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (789297510819769413152756616456937182255416111590646719483137162493383370780781823537589590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 263099170273256471050918872152312394085138703863548906494379054164461123593593941179196530078125 + (740842519667373144667187602746070600102931964209568897922003453564255246167776553410905597152 : Int) * 3) * (789297510819769413152756616456937182255416111590646719483137162493383370780781823537589590234375 : Int) = (265321697832258590484920434960550605885447499756177613188145064525153889332097270839429246869581 : Int) * 3 * 263099170273256471050918872152312394085138703863548906494379054164461123593593941179196530078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G009082P03LogY ^ 2) * q11EdgeS002G009082P03LogH2)) = N3.frac (265321697832258590484920434960550605885447499756177613188145064525153889332097270839429246869581) (789297510819769413152756616456937182255416111590646719483137162493383370780781823537589590234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (789297510819769413152756616456937182255416111590646719483137162493383370780781823537589590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (789297510819769413152756616456937182255416111590646719483137162493383370780781823537589590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (265321697832258590484920434960550605885447499756177613188145064525153889332097270839429246869581 : Int) * 789297510819769413152756616456937182255416111590646719483137162493383370780781823537589590234375 = (265321697832258590484920434960550605885447499756177613188145064525153889332097270839429246869581 : Int) * 789297510819769413152756616456937182255416111590646719483137162493383370780781823537589590234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G009082P03LogY ^ 2) * q11EdgeS002G009082P03LogH2)) = q11EdgeS002G009082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P03LogY ^ 2) 1 4 q11EdgeS002G009082P03LogH2 q11EdgeS002G009082P03LogH1 q11EdgeS002G009082P03LogH2_exact hBridge32
theorem q11EdgeS002G009082P03LogH0_exact : hsum (q11EdgeS002G009082P03LogY ^ 2) 0 6 = q11EdgeS002G009082P03LogH0 := by
  have hBridge1 : q11EdgeS002G009082P03LogY = N3.frac (-58051980453) (491703833435) := rfl
  have hInt2 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58051980453 : Int) * (-58051980453 : Int) * (241772659814674223899225 : Int) = (3370032434515494085209 : Int) * 491703833435 * 491703833435 := rfl
  have hBridge6 : (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogY) = N3.frac (3370032434515494085209) (241772659814674223899225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P03LogY ^ 2) = (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogY) := pow_two q11EdgeS002G009082P03LogY
  have hBridge8 : (q11EdgeS002G009082P03LogY ^ 2) = N3.frac (3370032434515494085209) (241772659814674223899225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P03LogH0 = N3.frac (63908233767757562848272259573696929258657633192435872654374767562089044184643259877580591856558060323308236259551662268) (63610186191999085945832444735643996304103816932647074288161046881754464414666127583539606231680907646930613431376953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P03LogH1 = N3.frac (265321697832258590484920434960550605885447499756177613188145064525153889332097270839429246869581) (789297510819769413152756616456937182255416111590646719483137162493383370780781823537589590234375) := rfl
  have hInt19 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (789297510819769413152756616456937182255416111590646719483137162493383370780781823537589590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63610186191999085945832444735643996304103816932647074288161046881754464414666127583539606231680907646930613431376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3370032434515494085209 : Int) * (265321697832258590484920434960550605885447499756177613188145064525153889332097270839429246869581 : Int) * (63610186191999085945832444735643996304103816932647074288161046881754464414666127583539606231680907646930613431376953125 : Int) = (298047575758476902439814838052932954553816259788798366213720680334579769977132294040985624877152676377622828174709143 : Int) * 241772659814674223899225 * 789297510819769413152756616456937182255416111590646719483137162493383370780781823537589590234375 := rfl
  have hBridge23 : ((q11EdgeS002G009082P03LogY ^ 2) * q11EdgeS002G009082P03LogH1) = N3.frac (298047575758476902439814838052932954553816259788798366213720680334579769977132294040985624877152676377622828174709143) (63610186191999085945832444735643996304103816932647074288161046881754464414666127583539606231680907646930613431376953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63610186191999085945832444735643996304103816932647074288161046881754464414666127583539606231680907646930613431376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (63610186191999085945832444735643996304103816932647074288161046881754464414666127583539606231680907646930613431376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 63610186191999085945832444735643996304103816932647074288161046881754464414666127583539606231680907646930613431376953125 + (298047575758476902439814838052932954553816259788798366213720680334579769977132294040985624877152676377622828174709143 : Int) * 1) * (63610186191999085945832444735643996304103816932647074288161046881754464414666127583539606231680907646930613431376953125 : Int) = (63908233767757562848272259573696929258657633192435872654374767562089044184643259877580591856558060323308236259551662268 : Int) * 1 * 63610186191999085945832444735643996304103816932647074288161046881754464414666127583539606231680907646930613431376953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G009082P03LogY ^ 2) * q11EdgeS002G009082P03LogH1)) = N3.frac (63908233767757562848272259573696929258657633192435872654374767562089044184643259877580591856558060323308236259551662268) (63610186191999085945832444735643996304103816932647074288161046881754464414666127583539606231680907646930613431376953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63610186191999085945832444735643996304103816932647074288161046881754464414666127583539606231680907646930613431376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (63610186191999085945832444735643996304103816932647074288161046881754464414666127583539606231680907646930613431376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63908233767757562848272259573696929258657633192435872654374767562089044184643259877580591856558060323308236259551662268 : Int) * 63610186191999085945832444735643996304103816932647074288161046881754464414666127583539606231680907646930613431376953125 = (63908233767757562848272259573696929258657633192435872654374767562089044184643259877580591856558060323308236259551662268 : Int) * 63610186191999085945832444735643996304103816932647074288161046881754464414666127583539606231680907646930613431376953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G009082P03LogY ^ 2) * q11EdgeS002G009082P03LogH1)) = q11EdgeS002G009082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P03LogY ^ 2) 0 5 q11EdgeS002G009082P03LogH1 q11EdgeS002G009082P03LogH0 q11EdgeS002G009082P03LogH1_exact hBridge32
theorem q11EdgeS002G009082P03LogP0_exact : (q11EdgeS002G009082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G009082P03LogP0 := by
  have hBridge1 : q11EdgeS002G009082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G009082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G009082P03LogP1_exact : (q11EdgeS002G009082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G009082P03LogP1 := by
  have hBridge1 : q11EdgeS002G009082P03LogP1 = N3.frac (3370032434515494085209) (241772659814674223899225) := rfl
  have hBridge2 : q11EdgeS002G009082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G009082P03LogY = N3.frac (-58051980453) (491703833435) := rfl
  have hInt4 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58051980453 : Int) * (-58051980453 : Int) * (241772659814674223899225 : Int) = (3370032434515494085209 : Int) * 491703833435 * 491703833435 := rfl
  have hBridge8 : (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogY) = N3.frac (3370032434515494085209) (241772659814674223899225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P03LogY ^ 2) = (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogY) := pow_two q11EdgeS002G009082P03LogY
  have hBridge10 : (q11EdgeS002G009082P03LogY ^ 2) = N3.frac (3370032434515494085209) (241772659814674223899225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3370032434515494085209 : Int) * (241772659814674223899225 : Int) = (3370032434515494085209 : Int) * 1 * 241772659814674223899225 := rfl
  have hBridge15 : (q11EdgeS002G009082P03LogP0 * (q11EdgeS002G009082P03LogY ^ 2)) = N3.frac (3370032434515494085209) (241772659814674223899225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3370032434515494085209 : Int) * 241772659814674223899225 = (3370032434515494085209 : Int) * 241772659814674223899225 := rfl
  have hBridge19 : (q11EdgeS002G009082P03LogP0 * (q11EdgeS002G009082P03LogY ^ 2)) = q11EdgeS002G009082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P03LogY ^ 2) 0 q11EdgeS002G009082P03LogP0 q11EdgeS002G009082P03LogP1 q11EdgeS002G009082P03LogP0_exact hBridge19
theorem q11EdgeS002G009082P03LogP2_exact : (q11EdgeS002G009082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G009082P03LogP2 := by
  have hBridge1 : q11EdgeS002G009082P03LogP2 = N3.frac (11357118609686427929644713489297463752573681) (58454019033862188325448043664354586162955600625) := rfl
  have hBridge2 : q11EdgeS002G009082P03LogP1 = N3.frac (3370032434515494085209) (241772659814674223899225) := rfl
  have hBridge3 : q11EdgeS002G009082P03LogY = N3.frac (-58051980453) (491703833435) := rfl
  have hInt4 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58051980453 : Int) * (-58051980453 : Int) * (241772659814674223899225 : Int) = (3370032434515494085209 : Int) * 491703833435 * 491703833435 := rfl
  have hBridge8 : (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogY) = N3.frac (3370032434515494085209) (241772659814674223899225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P03LogY ^ 2) = (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogY) := pow_two q11EdgeS002G009082P03LogY
  have hBridge10 : (q11EdgeS002G009082P03LogY ^ 2) = N3.frac (3370032434515494085209) (241772659814674223899225) := hBridge9.trans hBridge8
  have hInt11 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58454019033862188325448043664354586162955600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3370032434515494085209 : Int) * (3370032434515494085209 : Int) * (58454019033862188325448043664354586162955600625 : Int) = (11357118609686427929644713489297463752573681 : Int) * 241772659814674223899225 * 241772659814674223899225 := rfl
  have hBridge15 : (q11EdgeS002G009082P03LogP1 * (q11EdgeS002G009082P03LogY ^ 2)) = N3.frac (11357118609686427929644713489297463752573681) (58454019033862188325448043664354586162955600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58454019033862188325448043664354586162955600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58454019033862188325448043664354586162955600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11357118609686427929644713489297463752573681 : Int) * 58454019033862188325448043664354586162955600625 = (11357118609686427929644713489297463752573681 : Int) * 58454019033862188325448043664354586162955600625 := rfl
  have hBridge19 : (q11EdgeS002G009082P03LogP1 * (q11EdgeS002G009082P03LogY ^ 2)) = q11EdgeS002G009082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P03LogY ^ 2) 1 q11EdgeS002G009082P03LogP1 q11EdgeS002G009082P03LogP2 q11EdgeS002G009082P03LogP1_exact hBridge19
theorem q11EdgeS002G009082P03LogP3_exact : (q11EdgeS002G009082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G009082P03LogP3 := by
  have hBridge1 : q11EdgeS002G009082P03LogP3 = N3.frac (38273858077282776160816569647504874112660954433986360006464784329) (14132583658674454901204535111917894211541545204919969940053939347015625) := rfl
  have hBridge2 : q11EdgeS002G009082P03LogP2 = N3.frac (11357118609686427929644713489297463752573681) (58454019033862188325448043664354586162955600625) := rfl
  have hBridge3 : q11EdgeS002G009082P03LogY = N3.frac (-58051980453) (491703833435) := rfl
  have hInt4 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58051980453 : Int) * (-58051980453 : Int) * (241772659814674223899225 : Int) = (3370032434515494085209 : Int) * 491703833435 * 491703833435 := rfl
  have hBridge8 : (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogY) = N3.frac (3370032434515494085209) (241772659814674223899225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P03LogY ^ 2) = (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogY) := pow_two q11EdgeS002G009082P03LogY
  have hBridge10 : (q11EdgeS002G009082P03LogY ^ 2) = N3.frac (3370032434515494085209) (241772659814674223899225) := hBridge9.trans hBridge8
  have hInt11 : (58454019033862188325448043664354586162955600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14132583658674454901204535111917894211541545204919969940053939347015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11357118609686427929644713489297463752573681 : Int) * (3370032434515494085209 : Int) * (14132583658674454901204535111917894211541545204919969940053939347015625 : Int) = (38273858077282776160816569647504874112660954433986360006464784329 : Int) * 58454019033862188325448043664354586162955600625 * 241772659814674223899225 := rfl
  have hBridge15 : (q11EdgeS002G009082P03LogP2 * (q11EdgeS002G009082P03LogY ^ 2)) = N3.frac (38273858077282776160816569647504874112660954433986360006464784329) (14132583658674454901204535111917894211541545204919969940053939347015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14132583658674454901204535111917894211541545204919969940053939347015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14132583658674454901204535111917894211541545204919969940053939347015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38273858077282776160816569647504874112660954433986360006464784329 : Int) * 14132583658674454901204535111917894211541545204919969940053939347015625 = (38273858077282776160816569647504874112660954433986360006464784329 : Int) * 14132583658674454901204535111917894211541545204919969940053939347015625 := rfl
  have hBridge19 : (q11EdgeS002G009082P03LogP2 * (q11EdgeS002G009082P03LogY ^ 2)) = q11EdgeS002G009082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P03LogY ^ 2) 2 q11EdgeS002G009082P03LogP2 q11EdgeS002G009082P03LogP3 q11EdgeS002G009082P03LogP2_exact hBridge19
theorem q11EdgeS002G009082P03LogP4_exact : (q11EdgeS002G009082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G009082P03LogP4 := by
  have hBridge1 : q11EdgeS002G009082P03LogP4 = N3.frac (128984143114485781708481819958143423573644347158005009446107403898261234109751333889761) (3416872341211123000661284053926134988118684465760375409017909794343650955760960275054500390625) := rfl
  have hBridge2 : q11EdgeS002G009082P03LogP3 = N3.frac (38273858077282776160816569647504874112660954433986360006464784329) (14132583658674454901204535111917894211541545204919969940053939347015625) := rfl
  have hBridge3 : q11EdgeS002G009082P03LogY = N3.frac (-58051980453) (491703833435) := rfl
  have hInt4 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58051980453 : Int) * (-58051980453 : Int) * (241772659814674223899225 : Int) = (3370032434515494085209 : Int) * 491703833435 * 491703833435 := rfl
  have hBridge8 : (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogY) = N3.frac (3370032434515494085209) (241772659814674223899225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P03LogY ^ 2) = (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogY) := pow_two q11EdgeS002G009082P03LogY
  have hBridge10 : (q11EdgeS002G009082P03LogY ^ 2) = N3.frac (3370032434515494085209) (241772659814674223899225) := hBridge9.trans hBridge8
  have hInt11 : (14132583658674454901204535111917894211541545204919969940053939347015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3416872341211123000661284053926134988118684465760375409017909794343650955760960275054500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38273858077282776160816569647504874112660954433986360006464784329 : Int) * (3370032434515494085209 : Int) * (3416872341211123000661284053926134988118684465760375409017909794343650955760960275054500390625 : Int) = (128984143114485781708481819958143423573644347158005009446107403898261234109751333889761 : Int) * 14132583658674454901204535111917894211541545204919969940053939347015625 * 241772659814674223899225 := rfl
  have hBridge15 : (q11EdgeS002G009082P03LogP3 * (q11EdgeS002G009082P03LogY ^ 2)) = N3.frac (128984143114485781708481819958143423573644347158005009446107403898261234109751333889761) (3416872341211123000661284053926134988118684465760375409017909794343650955760960275054500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3416872341211123000661284053926134988118684465760375409017909794343650955760960275054500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3416872341211123000661284053926134988118684465760375409017909794343650955760960275054500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (128984143114485781708481819958143423573644347158005009446107403898261234109751333889761 : Int) * 3416872341211123000661284053926134988118684465760375409017909794343650955760960275054500390625 = (128984143114485781708481819958143423573644347158005009446107403898261234109751333889761 : Int) * 3416872341211123000661284053926134988118684465760375409017909794343650955760960275054500390625 := rfl
  have hBridge19 : (q11EdgeS002G009082P03LogP3 * (q11EdgeS002G009082P03LogY ^ 2)) = q11EdgeS002G009082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P03LogY ^ 2) 3 q11EdgeS002G009082P03LogP3 q11EdgeS002G009082P03LogP4 q11EdgeS002G009082P03LogP3_exact hBridge19
theorem q11EdgeS002G009082P03LogP5_exact : (q11EdgeS002G009082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G009082P03LogP5 := by
  have hBridge1 : q11EdgeS002G009082P03LogP5 = N3.frac (434680745834005422450696250356542960762512220308347802948388137510538935113225166266371601878243866346645049) (826106314181806310984836944618753198754595025099312653093000608853954083307352306279735145865985813596501473134765625) := rfl
  have hBridge2 : q11EdgeS002G009082P03LogP4 = N3.frac (128984143114485781708481819958143423573644347158005009446107403898261234109751333889761) (3416872341211123000661284053926134988118684465760375409017909794343650955760960275054500390625) := rfl
  have hBridge3 : q11EdgeS002G009082P03LogY = N3.frac (-58051980453) (491703833435) := rfl
  have hInt4 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58051980453 : Int) * (-58051980453 : Int) * (241772659814674223899225 : Int) = (3370032434515494085209 : Int) * 491703833435 * 491703833435 := rfl
  have hBridge8 : (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogY) = N3.frac (3370032434515494085209) (241772659814674223899225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P03LogY ^ 2) = (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogY) := pow_two q11EdgeS002G009082P03LogY
  have hBridge10 : (q11EdgeS002G009082P03LogY ^ 2) = N3.frac (3370032434515494085209) (241772659814674223899225) := hBridge9.trans hBridge8
  have hInt11 : (3416872341211123000661284053926134988118684465760375409017909794343650955760960275054500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (826106314181806310984836944618753198754595025099312653093000608853954083307352306279735145865985813596501473134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (128984143114485781708481819958143423573644347158005009446107403898261234109751333889761 : Int) * (3370032434515494085209 : Int) * (826106314181806310984836944618753198754595025099312653093000608853954083307352306279735145865985813596501473134765625 : Int) = (434680745834005422450696250356542960762512220308347802948388137510538935113225166266371601878243866346645049 : Int) * 3416872341211123000661284053926134988118684465760375409017909794343650955760960275054500390625 * 241772659814674223899225 := rfl
  have hBridge15 : (q11EdgeS002G009082P03LogP4 * (q11EdgeS002G009082P03LogY ^ 2)) = N3.frac (434680745834005422450696250356542960762512220308347802948388137510538935113225166266371601878243866346645049) (826106314181806310984836944618753198754595025099312653093000608853954083307352306279735145865985813596501473134765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (826106314181806310984836944618753198754595025099312653093000608853954083307352306279735145865985813596501473134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (826106314181806310984836944618753198754595025099312653093000608853954083307352306279735145865985813596501473134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (434680745834005422450696250356542960762512220308347802948388137510538935113225166266371601878243866346645049 : Int) * 826106314181806310984836944618753198754595025099312653093000608853954083307352306279735145865985813596501473134765625 = (434680745834005422450696250356542960762512220308347802948388137510538935113225166266371601878243866346645049 : Int) * 826106314181806310984836944618753198754595025099312653093000608853954083307352306279735145865985813596501473134765625 := rfl
  have hBridge19 : (q11EdgeS002G009082P03LogP4 * (q11EdgeS002G009082P03LogY ^ 2)) = q11EdgeS002G009082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P03LogY ^ 2) 4 q11EdgeS002G009082P03LogP4 q11EdgeS002G009082P03LogP5 q11EdgeS002G009082P03LogP4_exact hBridge19
theorem q11EdgeS002G009082P03LogP6_exact : (q11EdgeS002G009082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G009082P03LogP6 := by
  have hBridge1 : q11EdgeS002G009082P03LogP6 = N3.frac (1464888212119984007222384592594301096366728107406465194997244074018452564138452839615483997748337303479636170297298316420483980241) (199729920869432241594097324290114884761970722635395174113188076428777659619301517131825334899527376028063005619303116873781472013593994140625) := rfl
  have hBridge2 : q11EdgeS002G009082P03LogP5 = N3.frac (434680745834005422450696250356542960762512220308347802948388137510538935113225166266371601878243866346645049) (826106314181806310984836944618753198754595025099312653093000608853954083307352306279735145865985813596501473134765625) := rfl
  have hBridge3 : q11EdgeS002G009082P03LogY = N3.frac (-58051980453) (491703833435) := rfl
  have hInt4 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58051980453 : Int) * (-58051980453 : Int) * (241772659814674223899225 : Int) = (3370032434515494085209 : Int) * 491703833435 * 491703833435 := rfl
  have hBridge8 : (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogY) = N3.frac (3370032434515494085209) (241772659814674223899225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P03LogY ^ 2) = (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogY) := pow_two q11EdgeS002G009082P03LogY
  have hBridge10 : (q11EdgeS002G009082P03LogY ^ 2) = N3.frac (3370032434515494085209) (241772659814674223899225) := hBridge9.trans hBridge8
  have hInt11 : (826106314181806310984836944618753198754595025099312653093000608853954083307352306279735145865985813596501473134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (199729920869432241594097324290114884761970722635395174113188076428777659619301517131825334899527376028063005619303116873781472013593994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (434680745834005422450696250356542960762512220308347802948388137510538935113225166266371601878243866346645049 : Int) * (3370032434515494085209 : Int) * (199729920869432241594097324290114884761970722635395174113188076428777659619301517131825334899527376028063005619303116873781472013593994140625 : Int) = (1464888212119984007222384592594301096366728107406465194997244074018452564138452839615483997748337303479636170297298316420483980241 : Int) * 826106314181806310984836944618753198754595025099312653093000608853954083307352306279735145865985813596501473134765625 * 241772659814674223899225 := rfl
  have hBridge15 : (q11EdgeS002G009082P03LogP5 * (q11EdgeS002G009082P03LogY ^ 2)) = N3.frac (1464888212119984007222384592594301096366728107406465194997244074018452564138452839615483997748337303479636170297298316420483980241) (199729920869432241594097324290114884761970722635395174113188076428777659619301517131825334899527376028063005619303116873781472013593994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (199729920869432241594097324290114884761970722635395174113188076428777659619301517131825334899527376028063005619303116873781472013593994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (199729920869432241594097324290114884761970722635395174113188076428777659619301517131825334899527376028063005619303116873781472013593994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1464888212119984007222384592594301096366728107406465194997244074018452564138452839615483997748337303479636170297298316420483980241 : Int) * 199729920869432241594097324290114884761970722635395174113188076428777659619301517131825334899527376028063005619303116873781472013593994140625 = (1464888212119984007222384592594301096366728107406465194997244074018452564138452839615483997748337303479636170297298316420483980241 : Int) * 199729920869432241594097324290114884761970722635395174113188076428777659619301517131825334899527376028063005619303116873781472013593994140625 := rfl
  have hBridge19 : (q11EdgeS002G009082P03LogP5 * (q11EdgeS002G009082P03LogY ^ 2)) = q11EdgeS002G009082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P03LogY ^ 2) 5 q11EdgeS002G009082P03LogP5 q11EdgeS002G009082P03LogP6 q11EdgeS002G009082P03LogP5_exact hBridge19
def q11EdgeS002G009082P03LogPositive : QI := ⟨((315851808729 : Rat) / 274877906944), ((631703617461 : Rat) / 549755813888)⟩
theorem q11EdgeS002G009082P03LogPositive_exact : logPos q11EdgeS002G009082P03LogArgument q11EdgeS002G009082P03LogK = q11EdgeS002G009082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G009082P03LogArgument q11EdgeS002G009082P03LogK q11EdgeS002G009082P03LogDown q11EdgeS002G009082P03LogUp q11EdgeS002G009082P03LogY q11EdgeS002G009082P03LogH0 q11EdgeS002G009082P03LogP6 q11EdgeS002G009082P03LogPositive
    q11EdgeS002G009082P03LogDown_exact q11EdgeS002G009082P03LogUp_exact q11EdgeS002G009082P03LogY_exact q11EdgeS002G009082P03LogH0_exact q11EdgeS002G009082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P03LogDown = N3.frac (216825926491) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G009082P03LogUp = N3.frac (867303705965) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G009082P03LogY = N3.frac (-58051980453) (491703833435) := rfl
  have hBridge7 : q11EdgeS002G009082P03LogH0 = N3.frac (63908233767757562848272259573696929258657633192435872654374767562089044184643259877580591856558060323308236259551662268) (63610186191999085945832444735643996304103816932647074288161046881754464414666127583539606231680907646930613431376953125) := rfl
  have hBridge8 : q11EdgeS002G009082P03LogP6 = N3.frac (1464888212119984007222384592594301096366728107406465194997244074018452564138452839615483997748337303479636170297298316420483980241) (199729920869432241594097324290114884761970722635395174113188076428777659619301517131825334899527376028063005619303116873781472013593994140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (216825926491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216825926490 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G009082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (491703833435 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 491703833434 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-58051980453 : Int) * 1 < (0 : Int) * 491703833435 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58051980452 rfl
  have hBridge16 : q11EdgeS002G009082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G009082P03LogY) = N3.frac (58051980453) (491703833435) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-58051980453) (491703833435))
  have hInt18 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (63610186191999085945832444735643996304103816932647074288161046881754464414666127583539606231680907646930613431376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31277372396120055485581845838713938166170818807998029629426010588401423311116628368473217590267917033695988135664147162072802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-58051980453 : Int) * (63908233767757562848272259573696929258657633192435872654374767562089044184643259877580591856558060323308236259551662268 : Int) * (31277372396120055485581845838713938166170818807998029629426010588401423311116628368473217590267917033695988135664147162072802734375 : Int) = (-3709999537471616580110820217594396250269716703106531266787761231450811656852363845191507691389079497748284591633398932525593647404 : Int) * 491703833435 * 63610186191999085945832444735643996304103816932647074288161046881754464414666127583539606231680907646930613431376953125 := rfl
  have hBridge22 : (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogH0) = N3.frac (-3709999537471616580110820217594396250269716703106531266787761231450811656852363845191507691389079497748284591633398932525593647404) (31277372396120055485581845838713938166170818807998029629426010588401423311116628368473217590267917033695988135664147162072802734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31277372396120055485581845838713938166170818807998029629426010588401423311116628368473217590267917033695988135664147162072802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31277372396120055485581845838713938166170818807998029629426010588401423311116628368473217590267917033695988135664147162072802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3709999537471616580110820217594396250269716703106531266787761231450811656852363845191507691389079497748284591633398932525593647404 : Int) * (31277372396120055485581845838713938166170818807998029629426010588401423311116628368473217590267917033695988135664147162072802734375 : Int) = (-7419999074943233160221640435188792500539433406213062533575522462901623313704727690383015382778158995496569183266797865051187294808 : Int) * 1 * 31277372396120055485581845838713938166170818807998029629426010588401423311116628368473217590267917033695988135664147162072802734375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogH0)) = N3.frac (-7419999074943233160221640435188792500539433406213062533575522462901623313704727690383015382778158995496569183266797865051187294808) (31277372396120055485581845838713938166170818807998029629426010588401423311116628368473217590267917033695988135664147162072802734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (199729920869432241594097324290114884761970722635395174113188076428777659619301517131825334899527376028063005619303116873781472013593994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98207967743169041303802709621925828914014271825060932927553853769163739986098158690829843408950301362725304000719288800082182833561335350638240966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58051980453 : Int) * (1464888212119984007222384592594301096366728107406465194997244074018452564138452839615483997748337303479636170297298316420483980241 : Int) * (98207967743169041303802709621925828914014271825060932927553853769163739986098158690829843408950301362725304000719288800082182833561335350638240966796875 : Int) = (85039661855819429277946481193332735805477769410725802025804846373789293414673193031020421073420773154850567841650541063551744949750170229173 : Int) * 491703833435 * 199729920869432241594097324290114884761970722635395174113188076428777659619301517131825334899527376028063005619303116873781472013593994140625 := rfl
  have hBridge32 : ((-q11EdgeS002G009082P03LogY) * q11EdgeS002G009082P03LogP6) = N3.frac (85039661855819429277946481193332735805477769410725802025804846373789293414673193031020421073420773154850567841650541063551744949750170229173) (98207967743169041303802709621925828914014271825060932927553853769163739986098158690829843408950301362725304000719288800082182833561335350638240966796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (491703833435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-58051980453 : Int) * (-58051980453 : Int) * (241772659814674223899225 : Int) = (3370032434515494085209 : Int) * 491703833435 * 491703833435 := rfl
  have hBridge37 : (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogY) = N3.frac (3370032434515494085209) (241772659814674223899225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G009082P03LogY ^ 2) = (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogY) := pow_two q11EdgeS002G009082P03LogY
  have hBridge39 : (q11EdgeS002G009082P03LogY ^ 2) = N3.frac (3370032434515494085209) (241772659814674223899225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 241772659814674223899225 - (3370032434515494085209 : Int) * 1) * (241772659814674223899225 : Int) = (238402627380158729814016 : Int) * 1 * 241772659814674223899225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G009082P03LogY ^ 2)) = N3.frac (238402627380158729814016) (241772659814674223899225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (98207967743169041303802709621925828914014271825060932927553853769163739986098158690829843408950301362725304000719288800082182833561335350638240966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (241772659814674223899225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (96839061776398337625681026813853981636383211488966145970006865553804835319004067133765987818292421848038440128181959055934885342482120939929600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (238402627380158729814016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (85039661855819429277946481193332735805477769410725802025804846373789293414673193031020421073420773154850567841650541063551744949750170229173 : Int) * 241772659814674223899225 * (96839061776398337625681026813853981636383211488966145970006865553804835319004067133765987818292421848038440128181959055934885342482120939929600000000000 : Int) = (85039661855819429277946481193332735805477769410725802025804846373789293414673193031020421073420773154850567841650541063551744949750170229173 : Int) * 98207967743169041303802709621925828914014271825060932927553853769163739986098158690829843408950301362725304000719288800082182833561335350638240966796875 * (238402627380158729814016 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G009082P03LogY) * q11EdgeS002G009082P03LogP6) / ((1 : Rat) - (q11EdgeS002G009082P03LogY ^ 2))) = N3.frac (85039661855819429277946481193332735805477769410725802025804846373789293414673193031020421073420773154850567841650541063551744949750170229173) (96839061776398337625681026813853981636383211488966145970006865553804835319004067133765987818292421848038440128181959055934885342482120939929600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (96839061776398337625681026813853981636383211488966145970006865553804835319004067133765987818292421848038440128181959055934885342482120939929600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (48419530888199168812840513406926990818191605744483072985003432776902417659502033566882993909146210924019220064090979527967442671241060469964800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (85039661855819429277946481193332735805477769410725802025804846373789293414673193031020421073420773154850567841650541063551744949750170229173 : Int) * (48419530888199168812840513406926990818191605744483072985003432776902417659502033566882993909146210924019220064090979527967442671241060469964800000000000 : Int) = (85039661855819429277946481193332735805477769410725802025804846373789293414673193031020421073420773154850567841650541063551744949750170229173 : Int) * 1 * 96839061776398337625681026813853981636383211488966145970006865553804835319004067133765987818292421848038440128181959055934885342482120939929600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G009082P03LogY) * q11EdgeS002G009082P03LogP6) / ((1 : Rat) - (q11EdgeS002G009082P03LogY ^ 2)))) = N3.frac (85039661855819429277946481193332735805477769410725802025804846373789293414673193031020421073420773154850567841650541063551744949750170229173) (48419530888199168812840513406926990818191605744483072985003432776902417659502033566882993909146210924019220064090979527967442671241060469964800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G009082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G009082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G009082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G009082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((867303705965 : Int) * 274877906944 - (216825926491 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G009082P03LogUp - q11EdgeS002G009082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (867303705964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (216825926491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (867303705964 : Int) = (1 : Int) * 1099511627776 * (216825926491 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G009082P03LogUp - q11EdgeS002G009082P03LogDown) / q11EdgeS002G009082P03LogDown) = N3.frac (1) (867303705964) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (31277372396120055485581845838713938166170818807998029629426010588401423311116628368473217590267917033695988135664147162072802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (48419530888199168812840513406926990818191605744483072985003432776902417659502033566882993909146210924019220064090979527967442671241060469964800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (745660775678267199717743906466675658600150728465039323969052864764297231956331316929998106200851648229895988987001084730698617137112331237457920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7419999074943233160221640435188792500539433406213062533575522462901623313704727690383015382778158995496569183266797865051187294808 : Int) * 48419530888199168812840513406926990818191605744483072985003432776902417659502033566882993909146210924019220064090979527967442671241060469964800000000000 - (85039661855819429277946481193332735805477769410725802025804846373789293414673193031020421073420773154850567841650541063551744949750170229173 : Int) * 31277372396120055485581845838713938166170818807998029629426010588401423311116628368473217590267917033695988135664147162072802734375) * (745660775678267199717743906466675658600150728465039323969052864764297231956331316929998106200851648229895988987001084730698617137112331237457920000000000 : Int) = (-176894727463791019274774040643673820147763017498723874041413801111875374323185899902889853855828107431458412435933437780321792843891624219092638221772157 : Int) * 31277372396120055485581845838713938166170818807998029629426010588401423311116628368473217590267917033695988135664147162072802734375 * 48419530888199168812840513406926990818191605744483072985003432776902417659502033566882993909146210924019220064090979527967442671241060469964800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082P03LogY) * q11EdgeS002G009082P03LogP6) / ((1 : Rat) - (q11EdgeS002G009082P03LogY ^ 2))))) = N3.frac (-176894727463791019274774040643673820147763017498723874041413801111875374323185899902889853855828107431458412435933437780321792843891624219092638221772157) (745660775678267199717743906466675658600150728465039323969052864764297231956331316929998106200851648229895988987001084730698617137112331237457920000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G009082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (745660775678267199717743906466675658600150728465039323969052864764297231956331316929998106200851648229895988987001084730698617137112331237457920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (36409217562415390611217964182943147392585484788331998240676409412319200779117740084472563779338459386225390087255912340366143414898063048704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-176894727463791019274774040643673820147763017498723874041413801111875374323185899902889853855828107431458412435933437780321792843891624219092638221772157 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 745660775678267199717743906466675658600150728465039323969052864764297231956331316929998106200851648229895988987001084730698617137112331237457920000000000) * (36409217562415390611217964182943147392585484788331998240676409412319200779117740084472563779338459386225390087255912340366143414898063048704000000000000000000000 : Int) = (41836455135120824305737453085554427092881320812047798409252235708328136205431509360020905984480630855374520777215594682706782837596576652572063626408602638175511 : Int) * 745660775678267199717743906466675658600150728465039323969052864764297231956331316929998106200851648229895988987001084730698617137112331237457920000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082P03LogY) * q11EdgeS002G009082P03LogP6) / ((1 : Rat) - (q11EdgeS002G009082P03LogY ^ 2))))) + ((q11EdgeS002G009082P03LogK : Rat) * L2.lo)) = N3.frac (41836455135120824305737453085554427092881320812047798409252235708328136205431509360020905984480630855374520777215594682706782837596576652572063626408602638175511) (36409217562415390611217964182943147392585484788331998240676409412319200779117740084472563779338459386225390087255912340366143414898063048704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (31277372396120055485581845838713938166170818807998029629426010588401423311116628368473217590267917033695988135664147162072802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (48419530888199168812840513406926990818191605744483072985003432776902417659502033566882993909146210924019220064090979527967442671241060469964800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3728303878391335998588719532333378293000753642325196619845264323821486159781656584649990531004258241149479944935005423653493085685561656187289600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7419999074943233160221640435188792500539433406213062533575522462901623313704727690383015382778158995496569183266797865051187294808 : Int) * 48419530888199168812840513406926990818191605744483072985003432776902417659502033566882993909146210924019220064090979527967442671241060469964800000000000 + (85039661855819429277946481193332735805477769410725802025804846373789293414673193031020421073420773154850567841650541063551744949750170229173 : Int) * 31277372396120055485581845838713938166170818807998029629426010588401423311116628368473217590267917033695988135664147162072802734375) * (3728303878391335998588719532333378293000753642325196619845264323821486159781656584649990531004258241149479944935005423653493085685561656187289600000000000 : Int) = (-884473637305858988448074011109565342635041846179575793717817232047402925274365948328589597552363392311985263113820201453994780895671152373201664893568143 : Int) * 31277372396120055485581845838713938166170818807998029629426010588401423311116628368473217590267917033695988135664147162072802734375 * 48419530888199168812840513406926990818191605744483072985003432776902417659502033566882993909146210924019220064090979527967442671241060469964800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082P03LogY) * q11EdgeS002G009082P03LogP6) / ((1 : Rat) - (q11EdgeS002G009082P03LogY ^ 2))))) = N3.frac (-884473637305858988448074011109565342635041846179575793717817232047402925274365948328589597552363392311985263113820201453994780895671152373201664893568143) (3728303878391335998588719532333378293000753642325196619845264323821486159781656584649990531004258241149479944935005423653493085685561656187289600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3728303878391335998588719532333378293000753642325196619845264323821486159781656584649990531004258241149479944935005423653493085685561656187289600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (867303705964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3728303878391335998588719532333378293000753642325196619845264323821486159781656584649990531004258241149479944935005423653493085685561656187289600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-884473637305858988448074011109565342635041846179575793717817232047402925274365948328589597552363392311985263113820201453994780895671152373201664893568143 : Int) * 867303705964 + (1 : Int) * 3728303878391335998588719532333378293000753642325196619845264323821486159781656584649990531004258241149479944935005423653493085685561656187289600000000000) * (3728303878391335998588719532333378293000753642325196619845264323821486159781656584649990531004258241149479944935005423653493085685561656187289600000000000 : Int) = (-884473637301560259118597249650356400957966964415637557547260648351696566403040065767274463085663286487918298904611702284424172150044467595115264893568143 : Int) * 3728303878391335998588719532333378293000753642325196619845264323821486159781656584649990531004258241149479944935005423653493085685561656187289600000000000 * 867303705964 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082P03LogY) * q11EdgeS002G009082P03LogP6) / ((1 : Rat) - (q11EdgeS002G009082P03LogY ^ 2))))) + ((q11EdgeS002G009082P03LogUp - q11EdgeS002G009082P03LogDown) / q11EdgeS002G009082P03LogDown)) = N3.frac (-884473637301560259118597249650356400957966964415637557547260648351696566403040065767274463085663286487918298904611702284424172150044467595115264893568143) (3728303878391335998588719532333378293000753642325196619845264323821486159781656584649990531004258241149479944935005423653493085685561656187289600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G009082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3728303878391335998588719532333378293000753642325196619845264323821486159781656584649990531004258241149479944935005423653493085685561656187289600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (36409217562415390611217964182943147392585484788331998240676409412319200779117740084472563779338459386225390087255912340366143414898063048704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-884473637301560259118597249650356400957966964415637557547260648351696566403040065767274463085663286487918298904611702284424172150044467595115264893568143 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3728303878391335998588719532333378293000753642325196619845264323821486159781656584649990531004258241149479944935005423653493085685561656187289600000000000) * (36409217562415390611217964182943147392585484788331998240676409412319200779117740084472563779338459386225390087255912340366143414898063048704000000000000000000000 : Int) = (41836455135290695763381296457866881895401101692347100843293347666261053182507485555282798352772042611611569061757235337975178852823956187217131130184615971304169 : Int) * 3728303878391335998588719532333378293000753642325196619845264323821486159781656584649990531004258241149479944935005423653493085685561656187289600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082P03LogY) * q11EdgeS002G009082P03LogP6) / ((1 : Rat) - (q11EdgeS002G009082P03LogY ^ 2))))) + ((q11EdgeS002G009082P03LogUp - q11EdgeS002G009082P03LogDown) / q11EdgeS002G009082P03LogDown)) + ((q11EdgeS002G009082P03LogK : Rat) * L2.hi)) = N3.frac (41836455135290695763381296457866881895401101692347100843293347666261053182507485555282798352772042611611569061757235337975178852823956187217131130184615971304169) (36409217562415390611217964182943147392585484788331998240676409412319200779117740084472563779338459386225390087255912340366143414898063048704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (36409217562415390611217964182943147392585484788331998240676409412319200779117740084472563779338459386225390087255912340366143414898063048704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1263407234916 : Int) * 36409217562415390611217964182943147392585484788331998240676409412319200779117740084472563779338459386225390087255912340366143414898063048704000000000000000000000 ≤ (41836455135120824305737453085554427092881320812047798409252235708328136205431509360020905984480630855374520777215594682706782837596576652572063626408602638175511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7997260515336838827454906240394131455631543816070009501743395654061914790908285667100480889823989378782982459913532642888650507313217667100227589924058390593536 rfl
  have hInt115 : (41836455135120824305737453085554427092881320812047798409252235708328136205431509360020905984480630855374520777215594682706782837596576652572063626408602638175511 : Int) * 1099511627776 < ((1263407234916 : Int)+1) * 36409217562415390611217964182943147392585484788331998240676409412319200779117740084472563779338459386225390087255912340366143414898063048704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28411957047078551783763057942549015936953940972261988738933013758257285988209454417372082889514470007442407627342379697477492907584845381603772410075941609406463 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082P03LogY) * q11EdgeS002G009082P03LogP6) / ((1 : Rat) - (q11EdgeS002G009082P03LogY ^ 2))))) + ((q11EdgeS002G009082P03LogK : Rat) * L2.lo))) = N3.frac (1263407234916) 1099511627776 := root129_rdn_cert (1263407234916 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (36409217562415390611217964182943147392585484788331998240676409412319200779117740084472563779338459386225390087255912340366143414898063048704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1263407234922 : Int)-1) * 36409217562415390611217964182943147392585484788331998240676409412319200779117740084472563779338459386225390087255912340366143414898063048704000000000000000000000 < (41836455135290695763381296457866881895401101692347100843293347666261053182507485555282798352772042611611569061757235337975178852823956187217131130184615971304169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12726815609923949727421474522631296629432349204271900870241330269137774171950081726939490014391572301543766951447343812306088333370459909745674002094162804998143 rfl
  have hInt119 : (41836455135290695763381296457866881895401101692347100843293347666261053182507485555282798352772042611611569061757235337975178852823956187217131130184615971304169 : Int) * 1099511627776 ≤ (1263407234922 : Int) * 36409217562415390611217964182943147392585484788331998240676409412319200779117740084472563779338459386225390087255912340366143414898063048704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23682401952491440883796489660311850763153135584060097370435079143181426607167658357533073764946887084681623135808568528060055081527603138958325997905837195001856 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082P03LogY) * q11EdgeS002G009082P03LogP6) / ((1 : Rat) - (q11EdgeS002G009082P03LogY ^ 2))))) + ((q11EdgeS002G009082P03LogUp - q11EdgeS002G009082P03LogDown) / q11EdgeS002G009082P03LogDown)) + ((q11EdgeS002G009082P03LogK : Rat) * L2.hi))) = N3.frac (1263407234922) 1099511627776 := root129_rup_cert (1263407234922 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G009082P03LogPositive.lo = N3.frac (315851808729) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G009082P03LogPositive.hi = N3.frac (631703617461) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1263407234916 : Int) * 274877906944 = (315851808729 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082P03LogY) * q11EdgeS002G009082P03LogP6) / ((1 : Rat) - (q11EdgeS002G009082P03LogY ^ 2))))) + ((q11EdgeS002G009082P03LogK : Rat) * L2.lo))) = q11EdgeS002G009082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1263407234922 : Int) * 549755813888 = (631703617461 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G009082P03LogY * q11EdgeS002G009082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082P03LogY) * q11EdgeS002G009082P03LogP6) / ((1 : Rat) - (q11EdgeS002G009082P03LogY ^ 2))))) + ((q11EdgeS002G009082P03LogUp - q11EdgeS002G009082P03LogDown) / q11EdgeS002G009082P03LogDown)) + ((q11EdgeS002G009082P03LogK : Rat) * L2.hi))) = q11EdgeS002G009082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G009082P03LogValue : QI := ⟨((315851808729 : Rat) / 274877906944), ((631703617461 : Rat) / 549755813888)⟩
theorem q11EdgeS002G009082P03LogValue_exact : logI q11EdgeS002G009082P03LogArgument = q11EdgeS002G009082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G009082P03LogArgument q11EdgeS002G009082P03LogK q11EdgeS002G009082P03LogPositive q11EdgeS002G009082P03LogValue q11EdgeS002G009082P03LogK_exact q11EdgeS002G009082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P03LogArgument = N3.frac (19440509007561099719775124606320544566481) (6161355461963134856904338164938001562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6161355461963134856904338164938001562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6161355461963134856904338164938001562499 rfl
  have hInt7 : (0 : Int) * 6161355461963134856904338164938001562500 < (19440509007561099719775124606320544566481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19440509007561099719775124606320544566480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G009082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G009082P03LogPositive.lo = N3.frac (315851808729) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G009082P03LogPositive.hi = N3.frac (631703617461) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G009082P03LogValue.lo = N3.frac (315851808729) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G009082P03LogValue.hi = N3.frac (631703617461) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (315851808729 : Int) * 274877906944 = (315851808729 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G009082P03LogPositive.lo = q11EdgeS002G009082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (631703617461 : Int) * 549755813888 = (631703617461 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G009082P03LogPositive.hi = q11EdgeS002G009082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G009082P03AtanMagnitude : Rat := ((138885592013082053559 : Rat) / 12300460915625000000)
def q11EdgeS002G009082P03AtanReduced : Rat := ((12300460915625000000 : Rat) / 138885592013082053559)
def q11EdgeS002G009082P03AtanRatio : Rat := ((12300460915625000000 : Rat) / 138885592013082053559)
def q11EdgeS002G009082P03AtanDown : Rat := ((48689355057 : Rat) / 549755813888)
def q11EdgeS002G009082P03AtanUp : Rat := ((97378710115 : Rat) / 1099511627776)
def q11EdgeS002G009082P03AtanIndex : Nat := 0
theorem q11EdgeS002G009082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G009082P03AtanArgument = q11EdgeS002G009082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G009082P03AtanArgument = N3.frac (138885592013082053559) (12300460915625000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12300460915625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12300460915624999999 rfl
  have hInt5 : (0 : Int) * 12300460915625000000 ≤ (138885592013082053559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138885592013082053559 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G009082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G009082P03AtanMagnitude = N3.frac (138885592013082053559) (12300460915625000000) := rfl
  have hInt8 : (12300460915625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12300460915625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (138885592013082053559 : Int) * 12300460915625000000 = (138885592013082053559 : Int) * 12300460915625000000 := rfl
  have hBridge11 : q11EdgeS002G009082P03AtanArgument = q11EdgeS002G009082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G009082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G009082P03AtanMagnitude = q11EdgeS002G009082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G009082P03AtanMagnitude = N3.frac (138885592013082053559) (12300460915625000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12300460915625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12300460915624999999 rfl
  have hInt5 : (1 : Int) * 12300460915625000000 < (138885592013082053559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126585131097457053558 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G009082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12300460915625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (138885592013082053559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (138885592013082053559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12300460915625000000 * (138885592013082053559 : Int) = (12300460915625000000 : Int) * 1 * (138885592013082053559 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G009082P03AtanMagnitude) = N3.frac (12300460915625000000) (138885592013082053559) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G009082P03AtanReduced = N3.frac (12300460915625000000) (138885592013082053559) := rfl
  have hInt14 : (138885592013082053559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (138885592013082053559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12300460915625000000 : Int) * 138885592013082053559 = (12300460915625000000 : Int) * 138885592013082053559 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G009082P03AtanMagnitude) = q11EdgeS002G009082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G009082P03AtanIndex_exact : atIdx q11EdgeS002G009082P03AtanReduced = q11EdgeS002G009082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G009082P03AtanReduced = N3.frac (12300460915625000000) (138885592013082053559) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (138885592013082053559 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138885592013082053558 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12300460915625000000 : Int) * 8 < (1 : Int) * 138885592013082053559 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40481904688082053558 rfl
  have hBridge13 : q11EdgeS002G009082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G009082P03AtanIndex]
theorem q11EdgeS002G009082P03AtanRatio_exact : (q11EdgeS002G009082P03AtanReduced - (q11EdgeS002G009082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G009082P03AtanReduced * ((q11EdgeS002G009082P03AtanIndex : Rat) / 4)) = q11EdgeS002G009082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G009082P03AtanReduced = N3.frac (12300460915625000000) (138885592013082053559) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G009082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G009082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G009082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G009082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (138885592013082053559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (138885592013082053559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12300460915625000000 : Int) * 1 - (0 : Int) * 138885592013082053559) * (138885592013082053559 : Int) = (12300460915625000000 : Int) * 138885592013082053559 * 1 := rfl
  have hBridge16 : (q11EdgeS002G009082P03AtanReduced - ((q11EdgeS002G009082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (12300460915625000000) (138885592013082053559) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (138885592013082053559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12300460915625000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 138885592013082053559 * 1 := rfl
  have hBridge22 : (q11EdgeS002G009082P03AtanReduced * ((q11EdgeS002G009082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G009082P03AtanReduced * ((q11EdgeS002G009082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (138885592013082053559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (138885592013082053559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12300460915625000000 : Int) * 1 * (138885592013082053559 : Int) = (12300460915625000000 : Int) * 138885592013082053559 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G009082P03AtanReduced - ((q11EdgeS002G009082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G009082P03AtanReduced * ((q11EdgeS002G009082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12300460915625000000) (138885592013082053559) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G009082P03AtanRatio = N3.frac (12300460915625000000) (138885592013082053559) := rfl
  have hInt35 : (138885592013082053559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (138885592013082053559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12300460915625000000 : Int) * 138885592013082053559 = (12300460915625000000 : Int) * 138885592013082053559 := rfl
  have hBridge38 : ((q11EdgeS002G009082P03AtanReduced - ((q11EdgeS002G009082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G009082P03AtanReduced * ((q11EdgeS002G009082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G009082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G009082P03AtanDown_exact : rdn q11EdgeS002G009082P03AtanRatio = q11EdgeS002G009082P03AtanDown := by
  have hBridge1 : q11EdgeS002G009082P03AtanRatio = N3.frac (12300460915625000000) (138885592013082053559) := rfl
  have hInt2 : 0 < (138885592013082053559 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (97378710114 : Int) * 138885592013082053559 ≤ (12300460915625000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80720153182317004274 rfl
  have hInt4 : (12300460915625000000 : Int) * 1099511627776 < ((97378710114 : Int)+1) * 138885592013082053559 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58165438830765049284 rfl
  have hBridge5 : (rdn q11EdgeS002G009082P03AtanRatio) = N3.frac (97378710114) 1099511627776 := root129_rdn_cert (97378710114 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G009082P03AtanDown = N3.frac (48689355057) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97378710114 : Int) * 549755813888 = (48689355057 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G009082P03AtanRatio) = q11EdgeS002G009082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G009082P03AtanUp_exact : rup q11EdgeS002G009082P03AtanRatio = q11EdgeS002G009082P03AtanUp := by
  have hBridge1 : q11EdgeS002G009082P03AtanRatio = N3.frac (12300460915625000000) (138885592013082053559) := rfl
  have hInt2 : 0 < (138885592013082053559 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((97378710115 : Int)-1) * 138885592013082053559 < (12300460915625000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80720153182317004273 rfl
  have hInt4 : (12300460915625000000 : Int) * 1099511627776 ≤ (97378710115 : Int) * 138885592013082053559 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58165438830765049285 rfl
  have hBridge5 : (rup q11EdgeS002G009082P03AtanRatio) = N3.frac (97378710115) 1099511627776 := root129_rup_cert (97378710115 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G009082P03AtanUp = N3.frac (97378710115) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97378710115 : Int) * 1099511627776 = (97378710115 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G009082P03AtanRatio) = q11EdgeS002G009082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G009082P03AtanH0 : Rat := ((138334125299827108667750408423241270743407130216139191404289541132609432276274248572332805725926927072645807694001556379 : Rat) / (55 * 2 ^ 390))
def q11EdgeS002G009082P03AtanH1 : Rat := ((456755754345151808133727056071024576435878115163845608938871603670594958993011589247574035894927 : Rat) / (165 * 2 ^ 312))
def q11EdgeS002G009082P03AtanH2 : Rat := ((301985730716210934285934117691442435792715794961194727221931910535678299 : Rat) / (55 * 2 ^ 234))
def q11EdgeS002G009082P03AtanH3 : Rat := ((998691779912061561478536917304754804555970001735 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G009082P03AtanH4 : Rat := ((3303210124277430727182743 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G009082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G009082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G009082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G009082P03AtanP1 : Rat := ((2370653295866611473249 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G009082P03AtanP2 : Rat := ((5619997049203227714836107856476802242616001 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G009082P03AtanP3 : Rat := ((13323064527454262829276581386492265411603437228439174758390857249 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G009082P03AtanP4 : Rat := ((31584366833052986716349180848168194654274532895618177463950081233371359880127941232001 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G009082P03AtanP5 : Rat := ((74875583330637152541533317194995815860902681795868582634780986500027588743101290072049777282968678714241249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G009082P03AtanP6 : Rat := ((177504048402710079702545311802469521057635552467319967140256052728361969663980470687859689094457400424168199383637010873095848001 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G009082P03AtanH6_exact : hsum (-q11EdgeS002G009082P03AtanDown ^ 2) 6 0 = q11EdgeS002G009082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G009082P03AtanDown = N3.frac (48689355057) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48689355057 : Int) * (48689355057 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2370653295866611473249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanDown) = N3.frac (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P03AtanDown ^ 2) = (q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanDown) := pow_two q11EdgeS002G009082P03AtanDown
  have hBridge8 : (q11EdgeS002G009082P03AtanDown ^ 2) = N3.frac (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P03AtanDown ^ 2)) = N3.frac (-2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G009082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G009082P03AtanH5_exact : hsum (-q11EdgeS002G009082P03AtanDown ^ 2) 5 1 = q11EdgeS002G009082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G009082P03AtanDown = N3.frac (48689355057) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48689355057 : Int) * (48689355057 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2370653295866611473249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanDown) = N3.frac (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P03AtanDown ^ 2) = (q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanDown) := pow_two q11EdgeS002G009082P03AtanDown
  have hBridge8 : (q11EdgeS002G009082P03AtanDown ^ 2) = N3.frac (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P03AtanDown ^ 2)) = N3.frac (-2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2370653295866611473249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P03AtanDown ^ 2)) * q11EdgeS002G009082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G009082P03AtanDown ^ 2)) * q11EdgeS002G009082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G009082P03AtanDown ^ 2)) * q11EdgeS002G009082P03AtanH6)) = q11EdgeS002G009082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P03AtanDown ^ 2) 5 0 q11EdgeS002G009082P03AtanH6 q11EdgeS002G009082P03AtanH5 q11EdgeS002G009082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_90fff87112ccc1a5 : q11EdgeS002G009082P03AtanH4 = N3.frac (3303210124277430727182743) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G009082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P03AtanH4_exact : hsum (-q11EdgeS002G009082P03AtanDown ^ 2) 4 2 = q11EdgeS002G009082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G009082P03AtanDown = N3.frac (48689355057) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48689355057 : Int) * (48689355057 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2370653295866611473249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanDown) = N3.frac (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P03AtanDown ^ 2) = (q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanDown) := pow_two q11EdgeS002G009082P03AtanDown
  have hBridge8 : (q11EdgeS002G009082P03AtanDown ^ 2) = N3.frac (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P03AtanDown ^ 2)) = N3.frac (-2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P03AtanH4 = N3.frac (3303210124277430727182743) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_90fff87112ccc1a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2370653295866611473249 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2370653295866611473249 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P03AtanDown ^ 2)) * q11EdgeS002G009082P03AtanH5) = N3.frac (-2370653295866611473249) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2370653295866611473249 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3303210124277430727182743 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G009082P03AtanDown ^ 2)) * q11EdgeS002G009082P03AtanH5)) = N3.frac (3303210124277430727182743) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3303210124277430727182743 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3303210124277430727182743 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G009082P03AtanDown ^ 2)) * q11EdgeS002G009082P03AtanH5)) = q11EdgeS002G009082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P03AtanDown ^ 2) 4 1 q11EdgeS002G009082P03AtanH5 q11EdgeS002G009082P03AtanH4 q11EdgeS002G009082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8daa87435542983b : q11EdgeS002G009082P03AtanH3 = N3.frac (998691779912061561478536917304754804555970001735) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G009082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P03AtanH3_exact : hsum (-q11EdgeS002G009082P03AtanDown ^ 2) 3 3 = q11EdgeS002G009082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G009082P03AtanDown = N3.frac (48689355057) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48689355057 : Int) * (48689355057 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2370653295866611473249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanDown) = N3.frac (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P03AtanDown ^ 2) = (q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanDown) := pow_two q11EdgeS002G009082P03AtanDown
  have hBridge8 : (q11EdgeS002G009082P03AtanDown ^ 2) = N3.frac (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P03AtanDown ^ 2)) = N3.frac (-2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P03AtanH3 = N3.frac (998691779912061561478536917304754804555970001735) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8daa87435542983b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P03AtanH4 = N3.frac (3303210124277430727182743) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_90fff87112ccc1a5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2370653295866611473249 : Int) * (3303210124277430727182743 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-870085107562027826642343598241395922497660223 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P03AtanDown ^ 2)) * q11EdgeS002G009082P03AtanH4) = N3.frac (-870085107562027826642343598241395922497660223) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-870085107562027826642343598241395922497660223 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (998691779912061561478536917304754804555970001735 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G009082P03AtanDown ^ 2)) * q11EdgeS002G009082P03AtanH4)) = N3.frac (998691779912061561478536917304754804555970001735) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (998691779912061561478536917304754804555970001735 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (998691779912061561478536917304754804555970001735 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G009082P03AtanDown ^ 2)) * q11EdgeS002G009082P03AtanH4)) = q11EdgeS002G009082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P03AtanDown ^ 2) 3 2 q11EdgeS002G009082P03AtanH4 q11EdgeS002G009082P03AtanH3 q11EdgeS002G009082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_769bce9e1b2970b4 : q11EdgeS002G009082P03AtanH2 = N3.frac (301985730716210934285934117691442435792715794961194727221931910535678299) (((55 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G009082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P03AtanH2_exact : hsum (-q11EdgeS002G009082P03AtanDown ^ 2) 2 4 = q11EdgeS002G009082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G009082P03AtanDown = N3.frac (48689355057) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48689355057 : Int) * (48689355057 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2370653295866611473249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanDown) = N3.frac (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P03AtanDown ^ 2) = (q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanDown) := pow_two q11EdgeS002G009082P03AtanDown
  have hBridge8 : (q11EdgeS002G009082P03AtanDown ^ 2) = N3.frac (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P03AtanDown ^ 2)) = N3.frac (-2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P03AtanH2 = N3.frac (301985730716210934285934117691442435792715794961194727221931910535678299) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_769bce9e1b2970b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P03AtanH3 = N3.frac (998691779912061561478536917304754804555970001735) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8daa87435542983b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2370653295866611473249 : Int) * (998691779912061561478536917304754804555970001735 : Int) * (((11 * 2 ^ 234 : Nat) : Int) : Int) = (-338221708514774472239028049749336823026599962860456241043831062298145 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P03AtanDown ^ 2)) * q11EdgeS002G009082P03AtanH3) = N3.frac (-338221708514774472239028049749336823026599962860456241043831062298145) (((11 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 234 : Nat) : Int) + (-338221708514774472239028049749336823026599962860456241043831062298145 : Int) * 5) * (((55 * 2 ^ 234 : Nat) : Int) : Int) = (301985730716210934285934117691442435792715794961194727221931910535678299 : Int) * 5 * ((11 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G009082P03AtanDown ^ 2)) * q11EdgeS002G009082P03AtanH3)) = N3.frac (301985730716210934285934117691442435792715794961194727221931910535678299) (((55 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (301985730716210934285934117691442435792715794961194727221931910535678299 : Int) * ((55 * 2 ^ 234 : Nat) : Int) = (301985730716210934285934117691442435792715794961194727221931910535678299 : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G009082P03AtanDown ^ 2)) * q11EdgeS002G009082P03AtanH3)) = q11EdgeS002G009082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P03AtanDown ^ 2) 2 3 q11EdgeS002G009082P03AtanH3 q11EdgeS002G009082P03AtanH2 q11EdgeS002G009082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0f0c50ed23be2a75 : q11EdgeS002G009082P03AtanH1 = N3.frac (456755754345151808133727056071024576435878115163845608938871603670594958993011589247574035894927) (((165 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G009082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P03AtanH1_exact : hsum (-q11EdgeS002G009082P03AtanDown ^ 2) 1 5 = q11EdgeS002G009082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G009082P03AtanDown = N3.frac (48689355057) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48689355057 : Int) * (48689355057 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2370653295866611473249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanDown) = N3.frac (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P03AtanDown ^ 2) = (q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanDown) := pow_two q11EdgeS002G009082P03AtanDown
  have hBridge8 : (q11EdgeS002G009082P03AtanDown ^ 2) = N3.frac (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P03AtanDown ^ 2)) = N3.frac (-2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P03AtanH1 = N3.frac (456755754345151808133727056071024576435878115163845608938871603670594958993011589247574035894927) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0f0c50ed23be2a75
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P03AtanH2 = N3.frac (301985730716210934285934117691442435792715794961194727221931910535678299) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_769bce9e1b2970b4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-2370653295866611473249 : Int) * (301985730716210934285934117691442435792715794961194727221931910535678299 : Int) * (((55 * 2 ^ 312 : Nat) : Int) : Int) = (-715903467827072460276129537946711895265561520405503201479372253320020072557634640473908323451 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P03AtanDown ^ 2)) * q11EdgeS002G009082P03AtanH2) = N3.frac (-715903467827072460276129537946711895265561520405503201479372253320020072557634640473908323451) (((55 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 312 : Nat) : Int) + (-715903467827072460276129537946711895265561520405503201479372253320020072557634640473908323451 : Int) * 3) * (((165 * 2 ^ 312 : Nat) : Int) : Int) = (456755754345151808133727056071024576435878115163845608938871603670594958993011589247574035894927 : Int) * 3 * ((55 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G009082P03AtanDown ^ 2)) * q11EdgeS002G009082P03AtanH2)) = N3.frac (456755754345151808133727056071024576435878115163845608938871603670594958993011589247574035894927) (((165 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (456755754345151808133727056071024576435878115163845608938871603670594958993011589247574035894927 : Int) * ((165 * 2 ^ 312 : Nat) : Int) = (456755754345151808133727056071024576435878115163845608938871603670594958993011589247574035894927 : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G009082P03AtanDown ^ 2)) * q11EdgeS002G009082P03AtanH2)) = q11EdgeS002G009082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P03AtanDown ^ 2) 1 4 q11EdgeS002G009082P03AtanH2 q11EdgeS002G009082P03AtanH1 q11EdgeS002G009082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_02d8feccb4d64e7f : q11EdgeS002G009082P03AtanH0 = N3.frac (138334125299827108667750408423241270743407130216139191404289541132609432276274248572332805725926927072645807694001556379) (((55 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G009082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P03AtanH0_exact : hsum (-q11EdgeS002G009082P03AtanDown ^ 2) 0 6 = q11EdgeS002G009082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G009082P03AtanDown = N3.frac (48689355057) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48689355057 : Int) * (48689355057 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2370653295866611473249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanDown) = N3.frac (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P03AtanDown ^ 2) = (q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanDown) := pow_two q11EdgeS002G009082P03AtanDown
  have hBridge8 : (q11EdgeS002G009082P03AtanDown ^ 2) = N3.frac (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P03AtanDown ^ 2)) = N3.frac (-2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P03AtanH0 = N3.frac (138334125299827108667750408423241270743407130216139191404289541132609432276274248572332805725926927072645807694001556379) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_02d8feccb4d64e7f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P03AtanH1 = N3.frac (456755754345151808133727056071024576435878115163845608938871603670594958993011589247574035894927) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0f0c50ed23be2a75
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-2370653295866611473249 : Int) * (456755754345151808133727056071024576435878115163845608938871603670594958993011589247574035894927 : Int) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (-360936511481458159471812729264249850473552015899180866888451650335508359395932779845411491267975982993522831878435941 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P03AtanDown ^ 2)) * q11EdgeS002G009082P03AtanH1) = N3.frac (-360936511481458159471812729264249850473552015899180866888451650335508359395932779845411491267975982993522831878435941) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 390 : Nat) : Int) + (-360936511481458159471812729264249850473552015899180866888451650335508359395932779845411491267975982993522831878435941 : Int) * 1) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (138334125299827108667750408423241270743407130216139191404289541132609432276274248572332805725926927072645807694001556379 : Int) * 1 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G009082P03AtanDown ^ 2)) * q11EdgeS002G009082P03AtanH1)) = N3.frac (138334125299827108667750408423241270743407130216139191404289541132609432276274248572332805725926927072645807694001556379) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (138334125299827108667750408423241270743407130216139191404289541132609432276274248572332805725926927072645807694001556379 : Int) * ((55 * 2 ^ 390 : Nat) : Int) = (138334125299827108667750408423241270743407130216139191404289541132609432276274248572332805725926927072645807694001556379 : Int) * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G009082P03AtanDown ^ 2)) * q11EdgeS002G009082P03AtanH1)) = q11EdgeS002G009082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P03AtanDown ^ 2) 0 5 q11EdgeS002G009082P03AtanH1 q11EdgeS002G009082P03AtanH0 q11EdgeS002G009082P03AtanH1_exact hBridge33
theorem q11EdgeS002G009082P03AtanP0_exact : (q11EdgeS002G009082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G009082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G009082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G009082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fc6e772eea84b07c : q11EdgeS002G009082P03AtanP1 = N3.frac (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G009082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P03AtanP1_exact : (q11EdgeS002G009082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G009082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G009082P03AtanP1 = N3.frac (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fc6e772eea84b07c
  have hBridge2 : q11EdgeS002G009082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G009082P03AtanDown = N3.frac (48689355057) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48689355057 : Int) * (48689355057 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2370653295866611473249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanDown) = N3.frac (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P03AtanDown ^ 2) = (q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanDown) := pow_two q11EdgeS002G009082P03AtanDown
  have hBridge10 : (q11EdgeS002G009082P03AtanDown ^ 2) = N3.frac (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2370653295866611473249 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2370653295866611473249 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P03AtanP0 * (q11EdgeS002G009082P03AtanDown ^ 2)) = N3.frac (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2370653295866611473249 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2370653295866611473249 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P03AtanP0 * (q11EdgeS002G009082P03AtanDown ^ 2)) = q11EdgeS002G009082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P03AtanDown ^ 2) 0 q11EdgeS002G009082P03AtanP0 q11EdgeS002G009082P03AtanP1 q11EdgeS002G009082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_31ecd069139c7f68 : q11EdgeS002G009082P03AtanP2 = N3.frac (5619997049203227714836107856476802242616001) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G009082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P03AtanP2_exact : (q11EdgeS002G009082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G009082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G009082P03AtanP2 = N3.frac (5619997049203227714836107856476802242616001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_31ecd069139c7f68
  have hBridge2 : q11EdgeS002G009082P03AtanP1 = N3.frac (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fc6e772eea84b07c
  have hBridge3 : q11EdgeS002G009082P03AtanDown = N3.frac (48689355057) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48689355057 : Int) * (48689355057 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2370653295866611473249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanDown) = N3.frac (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P03AtanDown ^ 2) = (q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanDown) := pow_two q11EdgeS002G009082P03AtanDown
  have hBridge10 : (q11EdgeS002G009082P03AtanDown ^ 2) = N3.frac (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2370653295866611473249 : Int) * (2370653295866611473249 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5619997049203227714836107856476802242616001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P03AtanP1 * (q11EdgeS002G009082P03AtanDown ^ 2)) = N3.frac (5619997049203227714836107856476802242616001) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5619997049203227714836107856476802242616001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5619997049203227714836107856476802242616001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P03AtanP1 * (q11EdgeS002G009082P03AtanDown ^ 2)) = q11EdgeS002G009082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P03AtanDown ^ 2) 1 q11EdgeS002G009082P03AtanP1 q11EdgeS002G009082P03AtanP2 q11EdgeS002G009082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c8753860ed6df6e3 : q11EdgeS002G009082P03AtanP3 = N3.frac (13323064527454262829276581386492265411603437228439174758390857249) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G009082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P03AtanP3_exact : (q11EdgeS002G009082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G009082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G009082P03AtanP3 = N3.frac (13323064527454262829276581386492265411603437228439174758390857249) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c8753860ed6df6e3
  have hBridge2 : q11EdgeS002G009082P03AtanP2 = N3.frac (5619997049203227714836107856476802242616001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_31ecd069139c7f68
  have hBridge3 : q11EdgeS002G009082P03AtanDown = N3.frac (48689355057) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48689355057 : Int) * (48689355057 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2370653295866611473249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanDown) = N3.frac (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P03AtanDown ^ 2) = (q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanDown) := pow_two q11EdgeS002G009082P03AtanDown
  have hBridge10 : (q11EdgeS002G009082P03AtanDown ^ 2) = N3.frac (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5619997049203227714836107856476802242616001 : Int) * (2370653295866611473249 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (13323064527454262829276581386492265411603437228439174758390857249 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P03AtanP2 * (q11EdgeS002G009082P03AtanDown ^ 2)) = N3.frac (13323064527454262829276581386492265411603437228439174758390857249) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13323064527454262829276581386492265411603437228439174758390857249 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (13323064527454262829276581386492265411603437228439174758390857249 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P03AtanP2 * (q11EdgeS002G009082P03AtanDown ^ 2)) = q11EdgeS002G009082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P03AtanDown ^ 2) 2 q11EdgeS002G009082P03AtanP2 q11EdgeS002G009082P03AtanP3 q11EdgeS002G009082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c9dfc73c1ab1f5ed : q11EdgeS002G009082P03AtanP4 = N3.frac (31584366833052986716349180848168194654274532895618177463950081233371359880127941232001) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G009082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P03AtanP4_exact : (q11EdgeS002G009082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G009082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G009082P03AtanP4 = N3.frac (31584366833052986716349180848168194654274532895618177463950081233371359880127941232001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c9dfc73c1ab1f5ed
  have hBridge2 : q11EdgeS002G009082P03AtanP3 = N3.frac (13323064527454262829276581386492265411603437228439174758390857249) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c8753860ed6df6e3
  have hBridge3 : q11EdgeS002G009082P03AtanDown = N3.frac (48689355057) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48689355057 : Int) * (48689355057 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2370653295866611473249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanDown) = N3.frac (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P03AtanDown ^ 2) = (q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanDown) := pow_two q11EdgeS002G009082P03AtanDown
  have hBridge10 : (q11EdgeS002G009082P03AtanDown ^ 2) = N3.frac (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13323064527454262829276581386492265411603437228439174758390857249 : Int) * (2370653295866611473249 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (31584366833052986716349180848168194654274532895618177463950081233371359880127941232001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P03AtanP3 * (q11EdgeS002G009082P03AtanDown ^ 2)) = N3.frac (31584366833052986716349180848168194654274532895618177463950081233371359880127941232001) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31584366833052986716349180848168194654274532895618177463950081233371359880127941232001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (31584366833052986716349180848168194654274532895618177463950081233371359880127941232001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P03AtanP3 * (q11EdgeS002G009082P03AtanDown ^ 2)) = q11EdgeS002G009082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P03AtanDown ^ 2) 3 q11EdgeS002G009082P03AtanP3 q11EdgeS002G009082P03AtanP4 q11EdgeS002G009082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2f14e9b976aa0020 : q11EdgeS002G009082P03AtanP5 = N3.frac (74875583330637152541533317194995815860902681795868582634780986500027588743101290072049777282968678714241249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G009082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P03AtanP5_exact : (q11EdgeS002G009082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G009082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G009082P03AtanP5 = N3.frac (74875583330637152541533317194995815860902681795868582634780986500027588743101290072049777282968678714241249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2f14e9b976aa0020
  have hBridge2 : q11EdgeS002G009082P03AtanP4 = N3.frac (31584366833052986716349180848168194654274532895618177463950081233371359880127941232001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c9dfc73c1ab1f5ed
  have hBridge3 : q11EdgeS002G009082P03AtanDown = N3.frac (48689355057) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48689355057 : Int) * (48689355057 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2370653295866611473249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanDown) = N3.frac (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P03AtanDown ^ 2) = (q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanDown) := pow_two q11EdgeS002G009082P03AtanDown
  have hBridge10 : (q11EdgeS002G009082P03AtanDown ^ 2) = N3.frac (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31584366833052986716349180848168194654274532895618177463950081233371359880127941232001 : Int) * (2370653295866611473249 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (74875583330637152541533317194995815860902681795868582634780986500027588743101290072049777282968678714241249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P03AtanP4 * (q11EdgeS002G009082P03AtanDown ^ 2)) = N3.frac (74875583330637152541533317194995815860902681795868582634780986500027588743101290072049777282968678714241249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74875583330637152541533317194995815860902681795868582634780986500027588743101290072049777282968678714241249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (74875583330637152541533317194995815860902681795868582634780986500027588743101290072049777282968678714241249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P03AtanP4 * (q11EdgeS002G009082P03AtanDown ^ 2)) = q11EdgeS002G009082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P03AtanDown ^ 2) 4 q11EdgeS002G009082P03AtanP4 q11EdgeS002G009082P03AtanP5 q11EdgeS002G009082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_daa4dfa965188595 : q11EdgeS002G009082P03AtanP6 = N3.frac (177504048402710079702545311802469521057635552467319967140256052728361969663980470687859689094457400424168199383637010873095848001) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G009082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P03AtanP6_exact : (q11EdgeS002G009082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G009082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G009082P03AtanP6 = N3.frac (177504048402710079702545311802469521057635552467319967140256052728361969663980470687859689094457400424168199383637010873095848001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_daa4dfa965188595
  have hBridge2 : q11EdgeS002G009082P03AtanP5 = N3.frac (74875583330637152541533317194995815860902681795868582634780986500027588743101290072049777282968678714241249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2f14e9b976aa0020
  have hBridge3 : q11EdgeS002G009082P03AtanDown = N3.frac (48689355057) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48689355057 : Int) * (48689355057 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2370653295866611473249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanDown) = N3.frac (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P03AtanDown ^ 2) = (q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanDown) := pow_two q11EdgeS002G009082P03AtanDown
  have hBridge10 : (q11EdgeS002G009082P03AtanDown ^ 2) = N3.frac (2370653295866611473249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74875583330637152541533317194995815860902681795868582634780986500027588743101290072049777282968678714241249 : Int) * (2370653295866611473249 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (177504048402710079702545311802469521057635552467319967140256052728361969663980470687859689094457400424168199383637010873095848001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P03AtanP5 * (q11EdgeS002G009082P03AtanDown ^ 2)) = N3.frac (177504048402710079702545311802469521057635552467319967140256052728361969663980470687859689094457400424168199383637010873095848001) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (177504048402710079702545311802469521057635552467319967140256052728361969663980470687859689094457400424168199383637010873095848001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (177504048402710079702545311802469521057635552467319967140256052728361969663980470687859689094457400424168199383637010873095848001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P03AtanP5 * (q11EdgeS002G009082P03AtanDown ^ 2)) = q11EdgeS002G009082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P03AtanDown ^ 2) 5 q11EdgeS002G009082P03AtanP5 q11EdgeS002G009082P03AtanP6 q11EdgeS002G009082P03AtanP5_exact hBridge19
def q11EdgeS002G009082P03AtanSeries : QI := ⟨((26463444057171298961682240950006211156349987839037297370383663281050964356954794099293074340152419145239639021989648790075101671036140712660303457508996281 : Rat) / (715 * 2 ^ 507)), ((26463444057444716710096980770117406430711455848999568299521015244420625564427237990466496711899517083517609601045865838903559129399703556615980040051936071 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS002G009082P03AtanShifted : QI := ⟨((26463444057171298961682240950006211156349987839037297370383663281050964356954794099293074340152419145239639021989648790075101671036140712660303457508996281 : Rat) / (715 * 2 ^ 507)), ((26463444057444716710096980770117406430711455848999568299521015244420625564427237990466496711899517083517609601045865838903559129399703556615980040051936071 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS002G009082P03AtanPositive : QI := ⟨((8470856329542619892189779752443802067509863802999433847828982343444355115980572813106605384525779310450882966907853145597599928912291680609774539768689823462671157975317 : Rat) / (13637542724609375 * 2 ^ 507)), ((8470856329547834921904605256027413933394253749273820831723171937019622290799374655247074233650342089202114255308589969464266783866445396362366519732723654980104384259819 : Rat) / (13637542724609375 * 2 ^ 507))⟩
def q11EdgeS002G009082P03AtanValue : QI := ⟨((1629983531949 : Rat) / 1099511627776), ((1629983531951 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e3163091237a6469 : q11EdgeS002G009082P03AtanSeries.lo = N3.frac (26463444057171298961682240950006211156349987839037297370383663281050964356954794099293074340152419145239639021989648790075101671036140712660303457508996281) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G009082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f1df1ceae4a36a17 : q11EdgeS002G009082P03AtanSeries.hi = N3.frac (26463444057444716710096980770117406430711455848999568299521015244420625564427237990466496711899517083517609601045865838903559129399703556615980040051936071) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G009082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P03AtanSeries_exact : atser q11EdgeS002G009082P03AtanRatio = q11EdgeS002G009082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G009082P03AtanRatio q11EdgeS002G009082P03AtanDown q11EdgeS002G009082P03AtanUp q11EdgeS002G009082P03AtanH0 q11EdgeS002G009082P03AtanP6 q11EdgeS002G009082P03AtanSeries
    q11EdgeS002G009082P03AtanDown_exact q11EdgeS002G009082P03AtanUp_exact q11EdgeS002G009082P03AtanH0_exact q11EdgeS002G009082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P03AtanDown = N3.frac (48689355057) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G009082P03AtanUp = N3.frac (97378710115) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G009082P03AtanH0 = N3.frac (138334125299827108667750408423241270743407130216139191404289541132609432276274248572332805725926927072645807694001556379) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_02d8feccb4d64e7f
  have hBridge7 : q11EdgeS002G009082P03AtanP6 = N3.frac (177504048402710079702545311802469521057635552467319967140256052728361969663980470687859689094457400424168199383637010873095848001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_daa4dfa965188595
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (48689355057 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48689355057 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G009082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (48689355057 : Int) * (138334125299827108667750408423241270743407130216139191404289541132609432276274248572332805725926927072645807694001556379 : Int) * (((55 * 2 ^ 429 : Nat) : Int) : Int) = (6735399343222808674637821881175957762001616104999034242016335901037226569006712605844187324758658782676997363215784187647734258603 : Int) * 549755813888 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanH0) = N3.frac (6735399343222808674637821881175957762001616104999034242016335901037226569006712605844187324758658782676997363215784187647734258603) (((55 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (48689355057 : Int) * (177504048402710079702545311802469521057635552467319967140256052728361969663980470687859689094457400424168199383637010873095848001 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (8642557636734464791669997632981211160195955574987694269317499869184529514985408121235181421717667180013547863678270978406333312113192691057 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanP6) = N3.frac (8642557636734464791669997632981211160195955574987694269317499869184529514985408121235181421717667180013547863678270978406333312113192691057) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8642557636734464791669997632981211160195955574987694269317499869184529514985408121235181421717667180013547863678270978406333312113192691057 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (8642557636734464791669997632981211160195955574987694269317499869184529514985408121235181421717667180013547863678270978406333312113192691057 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanP6) / (13 : Rat)) = N3.frac (8642557636734464791669997632981211160195955574987694269317499869184529514985408121235181421717667180013547863678270978406333312113192691057) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((6735399343222808674637821881175957762001616104999034242016335901037226569006712605844187324758658782676997363215784187647734258603 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (8642557636734464791669997632981211160195955574987694269317499869184529514985408121235181421717667180013547863678270978406333312113192691057 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (26463444057171298961682240950006211156349987839037297370383663281050964356954794099293074340152419145239639021989648790075101671036140712660303457508996281 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanH0) - ((q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanP6) / (13 : Rat))) = N3.frac (26463444057171298961682240950006211156349987839037297370383663281050964356954794099293074340152419145239639021989648790075101671036140712660303457508996281) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((6735399343222808674637821881175957762001616104999034242016335901037226569006712605844187324758658782676997363215784187647734258603 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (8642557636734464791669997632981211160195955574987694269317499869184529514985408121235181421717667180013547863678270978406333312113192691057 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (26463444057172249643022281741133294856089615772264918925496911927420589281940404397539722735045755015196027965379450280340106280843765409324635908705012551 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanH0) + ((q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanP6) / (13 : Rat))) = N3.frac (26463444057172249643022281741133294856089615772264918925496911927420589281940404397539722735045755015196027965379450280340106280843765409324635908705012551) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((97378710115 : Int) * 549755813888 - (48689355057 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G009082P03AtanUp - q11EdgeS002G009082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((26463444057172249643022281741133294856089615772264918925496911927420589281940404397539722735045755015196027965379450280340106280843765409324635908705012551 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 507 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (26463444057444716710096980770117406430711455848999568299521015244420625564427237990466496711899517083517609601045865838903559129399703556615980040051936071 : Int) * ((715 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanH0) + ((q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G009082P03AtanUp - q11EdgeS002G009082P03AtanDown)) = N3.frac (26463444057444716710096980770117406430711455848999568299521015244420625564427237990466496711899517083517609601045865838903559129399703556615980040051936071) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G009082P03AtanSeries.lo = N3.frac (26463444057171298961682240950006211156349987839037297370383663281050964356954794099293074340152419145239639021989648790075101671036140712660303457508996281) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e3163091237a6469
  have hBridge52 : q11EdgeS002G009082P03AtanSeries.hi = N3.frac (26463444057444716710096980770117406430711455848999568299521015244420625564427237990466496711899517083517609601045865838903559129399703556615980040051936071) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f1df1ceae4a36a17
  have hInt53 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (26463444057171298961682240950006211156349987839037297370383663281050964356954794099293074340152419145239639021989648790075101671036140712660303457508996281 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (26463444057171298961682240950006211156349987839037297370383663281050964356954794099293074340152419145239639021989648790075101671036140712660303457508996281 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanH0) - ((q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanP6) / (13 : Rat))) = q11EdgeS002G009082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (26463444057444716710096980770117406430711455848999568299521015244420625564427237990466496711899517083517609601045865838903559129399703556615980040051936071 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (26463444057444716710096980770117406430711455848999568299521015244420625564427237990466496711899517083517609601045865838903559129399703556615980040051936071 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanH0) + ((q11EdgeS002G009082P03AtanDown * q11EdgeS002G009082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G009082P03AtanUp - q11EdgeS002G009082P03AtanDown)) = q11EdgeS002G009082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e8af041f69f5260c : q11EdgeS002G009082P03AtanShifted.lo = N3.frac (26463444057171298961682240950006211156349987839037297370383663281050964356954794099293074340152419145239639021989648790075101671036140712660303457508996281) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G009082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d5878a24458cceae : q11EdgeS002G009082P03AtanShifted.hi = N3.frac (26463444057444716710096980770117406430711455848999568299521015244420625564427237990466496711899517083517609601045865838903559129399703556615980040051936071) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G009082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P03AtanShifted_exact : atanS q11EdgeS002G009082P03AtanReduced = q11EdgeS002G009082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G009082P03AtanReduced q11EdgeS002G009082P03AtanRatio q11EdgeS002G009082P03AtanIndex q11EdgeS002G009082P03AtanSeries q11EdgeS002G009082P03AtanShifted
    q11EdgeS002G009082P03AtanIndex_exact q11EdgeS002G009082P03AtanRatio_exact q11EdgeS002G009082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P03AtanSeries.lo = N3.frac (26463444057171298961682240950006211156349987839037297370383663281050964356954794099293074340152419145239639021989648790075101671036140712660303457508996281) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e3163091237a6469
  have hBridge5 : q11EdgeS002G009082P03AtanSeries.hi = N3.frac (26463444057444716710096980770117406430711455848999568299521015244420625564427237990466496711899517083517609601045865838903559129399703556615980040051936071) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f1df1ceae4a36a17
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (26463444057171298961682240950006211156349987839037297370383663281050964356954794099293074340152419145239639021989648790075101671036140712660303457508996281 : Int) * 1) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (26463444057171298961682240950006211156349987839037297370383663281050964356954794099293074340152419145239639021989648790075101671036140712660303457508996281 : Int) * 1 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G009082P03AtanSeries.lo) = N3.frac (26463444057171298961682240950006211156349987839037297370383663281050964356954794099293074340152419145239639021989648790075101671036140712660303457508996281) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (26463444057444716710096980770117406430711455848999568299521015244420625564427237990466496711899517083517609601045865838903559129399703556615980040051936071 : Int) * 1) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (26463444057444716710096980770117406430711455848999568299521015244420625564427237990466496711899517083517609601045865838903559129399703556615980040051936071 : Int) * 1 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G009082P03AtanSeries.hi) = N3.frac (26463444057444716710096980770117406430711455848999568299521015244420625564427237990466496711899517083517609601045865838903559129399703556615980040051936071) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G009082P03AtanShifted.lo = N3.frac (26463444057171298961682240950006211156349987839037297370383663281050964356954794099293074340152419145239639021989648790075101671036140712660303457508996281) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e8af041f69f5260c
  have hBridge17 : q11EdgeS002G009082P03AtanShifted.hi = N3.frac (26463444057444716710096980770117406430711455848999568299521015244420625564427237990466496711899517083517609601045865838903559129399703556615980040051936071) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d5878a24458cceae
  have hInt18 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (26463444057171298961682240950006211156349987839037297370383663281050964356954794099293074340152419145239639021989648790075101671036140712660303457508996281 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (26463444057171298961682240950006211156349987839037297370383663281050964356954794099293074340152419145239639021989648790075101671036140712660303457508996281 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G009082P03AtanSeries.lo) = q11EdgeS002G009082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (26463444057444716710096980770117406430711455848999568299521015244420625564427237990466496711899517083517609601045865838903559129399703556615980040051936071 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (26463444057444716710096980770117406430711455848999568299521015244420625564427237990466496711899517083517609601045865838903559129399703556615980040051936071 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G009082P03AtanSeries.hi) = q11EdgeS002G009082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G009082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ecf1023182454a1b : q11EdgeS002G009082P03AtanPositive.lo = N3.frac (8470856329542619892189779752443802067509863802999433847828982343444355115980572813106605384525779310450882966907853145597599928912291680609774539768689823462671157975317) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G009082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7bdae0621aae9f5e : q11EdgeS002G009082P03AtanPositive.hi = N3.frac (8470856329547834921904605256027413933394253749273820831723171937019622290799374655247074233650342089202114255308589969464266783866445396362366519732723654980104384259819) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G009082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P03AtanPositive_exact : atanP q11EdgeS002G009082P03AtanMagnitude = q11EdgeS002G009082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G009082P03AtanMagnitude q11EdgeS002G009082P03AtanReduced q11EdgeS002G009082P03AtanShifted q11EdgeS002G009082P03AtanPositive
    q11EdgeS002G009082P03AtanReduced_exact q11EdgeS002G009082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P03AtanMagnitude = N3.frac (138885592013082053559) (12300460915625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12300460915625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12300460915624999999 rfl
  have hInt7 : (1 : Int) * 12300460915625000000 < (138885592013082053559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126585131097457053558 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G009082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G009082P03AtanShifted.lo = N3.frac (26463444057171298961682240950006211156349987839037297370383663281050964356954794099293074340152419145239639021989648790075101671036140712660303457508996281) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e8af041f69f5260c
  have hBridge24 : q11EdgeS002G009082P03AtanShifted.hi = N3.frac (26463444057444716710096980770117406430711455848999568299521015244420625564427237990466496711899517083517609601045865838903559129399703556615980040051936071) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d5878a24458cceae
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 507 : Nat) : Int) - (26463444057444716710096980770117406430711455848999568299521015244420625564427237990466496711899517083517609601045865838903559129399703556615980040051936071 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8470856329542619892189779752443802067509863802999433847828982343444355115980572813106605384525779310450882966907853145597599928912291680609774539768689823462671157975317 : Int) * 100000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G009082P03AtanShifted.hi) = N3.frac (8470856329542619892189779752443802067509863802999433847828982343444355115980572813106605384525779310450882966907853145597599928912291680609774539768689823462671157975317) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 507 : Nat) : Int) - (26463444057171298961682240950006211156349987839037297370383663281050964356954794099293074340152419145239639021989648790075101671036140712660303457508996281 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8470856329547834921904605256027413933394253749273820831723171937019622290799374655247074233650342089202114255308589969464266783866445396362366519732723654980104384259819 : Int) * 200000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G009082P03AtanShifted.lo) = N3.frac (8470856329547834921904605256027413933394253749273820831723171937019622290799374655247074233650342089202114255308589969464266783866445396362366519732723654980104384259819) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G009082P03AtanPositive.lo = N3.frac (8470856329542619892189779752443802067509863802999433847828982343444355115980572813106605384525779310450882966907853145597599928912291680609774539768689823462671157975317) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ecf1023182454a1b
  have hBridge46 : q11EdgeS002G009082P03AtanPositive.hi = N3.frac (8470856329547834921904605256027413933394253749273820831723171937019622290799374655247074233650342089202114255308589969464266783866445396362366519732723654980104384259819) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7bdae0621aae9f5e
  have hInt47 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (8470856329542619892189779752443802067509863802999433847828982343444355115980572813106605384525779310450882966907853145597599928912291680609774539768689823462671157975317 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8470856329542619892189779752443802067509863802999433847828982343444355115980572813106605384525779310450882966907853145597599928912291680609774539768689823462671157975317 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G009082P03AtanShifted.hi) = q11EdgeS002G009082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (8470856329547834921904605256027413933394253749273820831723171937019622290799374655247074233650342089202114255308589969464266783866445396362366519732723654980104384259819 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8470856329547834921904605256027413933394253749273820831723171937019622290799374655247074233650342089202114255308589969464266783866445396362366519732723654980104384259819 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G009082P03AtanShifted.lo) = q11EdgeS002G009082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G009082P03AtanValue_exact : atanI q11EdgeS002G009082P03AtanArgument = q11EdgeS002G009082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G009082P03AtanArgument q11EdgeS002G009082P03AtanMagnitude q11EdgeS002G009082P03AtanPositive q11EdgeS002G009082P03AtanValue
    q11EdgeS002G009082P03AtanMagnitude_exact q11EdgeS002G009082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P03AtanArgument = N3.frac (138885592013082053559) (12300460915625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12300460915625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12300460915624999999 rfl
  have hInt7 : (0 : Int) * 12300460915625000000 ≤ (138885592013082053559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138885592013082053559 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G009082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G009082P03AtanPositive.lo = N3.frac (8470856329542619892189779752443802067509863802999433847828982343444355115980572813106605384525779310450882966907853145597599928912291680609774539768689823462671157975317) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ecf1023182454a1b
  have hBridge10 : q11EdgeS002G009082P03AtanPositive.hi = N3.frac (8470856329547834921904605256027413933394253749273820831723171937019622290799374655247074233650342089202114255308589969464266783866445396362366519732723654980104384259819) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7bdae0621aae9f5e
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1629983531949 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) ≤ (8470856329542619892189779752443802067509863802999433847828982343444355115980572813106605384525779310450882966907853145597599928912291680609774539768689823462671157975317 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2539632700038711951791961463695402645939449907655680698634576677149186149061159148954005616181072623481373997911381824310101113715695306043965547158041678447639099604992 rfl
  have hInt13 : (8470856329542619892189779752443802067509863802999433847828982343444355115980572813106605384525779310450882966907853145597599928912291680609774539768689823462671157975317 : Int) * 1099511627776 < ((1629983531949 : Int)+1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3174415846459680228528914105718008960102784132678282495898024221749094281674539842114202674866343080529573216813240858237726860967673971380667990992358321552360900395007 rfl
  have hBridge14 : (rdn q11EdgeS002G009082P03AtanPositive.lo) = N3.frac (1629983531949) 1099511627776 := root129_rdn_cert (1629983531949 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1629983531951 : Int)-1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) < (8470856329547834921904605256027413933394253749273820831723171937019622290799374655247074233650342089202114255308589969464266783866445396362366519732723654980104384259819 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2559569964188318296487089870216182696777635265369212884403858737372477020179756502655170774201715393226279790609839219910314998683546810036948035874780431907781601132543 rfl
  have hInt17 : (8470856329547834921904605256027413933394253749273820831723171937019622290799374655247074233650342089202114255308589969464266783866445396362366519732723654980104384259819 : Int) * 1099511627776 ≤ (1629983531951 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3154478582310073883833785699197228909264598774964750310128742161525803410555942488413037516845700310784667424114783462637512975999822467387685502275619568092218398867456 rfl
  have hBridge18 : (rup q11EdgeS002G009082P03AtanPositive.hi) = N3.frac (1629983531951) 1099511627776 := root129_rup_cert (1629983531951 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G009082P03AtanValue.lo = N3.frac (1629983531949) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G009082P03AtanValue.hi = N3.frac (1629983531951) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1629983531949 : Int) * 1099511627776 = (1629983531949 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G009082P03AtanPositive.lo) = q11EdgeS002G009082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1629983531951 : Int) * 1099511627776 = (1629983531951 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G009082P03AtanPositive.hi) = q11EdgeS002G009082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G009082P03 : EV := ⟨⟨((-143074855539 : Rat) / 274877906944), ((-286149711075 : Rat) / 549755813888)⟩, ⟨((315851808729 : Rat) / 549755813888), ((631703617461 : Rat) / 1099511627776)⟩, ⟨((1629983531949 : Rat) / 1099511627776), ((1629983531951 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G009082P03AtU_exact : edge q11EdgeS002G009082P03U q11EdgeS002G009082Y = q11EdgeS002G009082P03 := by
  refine q11Edge082_exact q11EdgeS002G009082P03U q11EdgeS002G009082Y q11EdgeS002G009082P03LogArgument q11EdgeS002G009082P03AtanArgument q11EdgeS002G009082P03LogValue q11EdgeS002G009082P03AtanValue q11EdgeS002G009082P03
    q11EdgeS002G009082P03LogArgument_exact q11EdgeS002G009082P03AtanArgument_exact q11EdgeS002G009082P03LogValue_exact q11EdgeS002G009082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P03U = N3.frac (138885592013082053559) (78494302098707361250) := rfl
  have hBridge5 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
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
  have hInt17 : 0 < (78494302098707361250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78494302098707361249 rfl
  have hInt18 : (0 : Int) * 78494302098707361250 ≤ (138885592013082053559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138885592013082053559 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G009082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62795441678965889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62795441678965888 rfl
  have hInt22 : (0 : Int) * 62795441678965889 ≤ (9840368732500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9840368732500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G009082P03LogValue.lo = N3.frac (315851808729) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G009082P03LogValue.hi = N3.frac (631703617461) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (315851808729 : Int) * (549755813888 : Int) = (315851808729 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P03LogValue.lo) = N3.frac (315851808729) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (631703617461 : Int) * (1099511627776 : Int) = (631703617461 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P03LogValue.hi) = N3.frac (631703617461) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G009082P03AtanValue.lo = N3.frac (1629983531949) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G009082P03AtanValue.hi = N3.frac (1629983531951) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((315851808729 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-233904005159 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P03LogValue.lo) - (1 : Rat)) = N3.frac (-233904005159) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78494302098707361250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43152698935845411896730583040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (138885592013082053559 : Int) * (-233904005159 : Int) * (43152698935845411896730583040000 : Int) = (-32485896230738713851154650310881 : Int) * 78494302098707361250 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P03LogValue.lo) - (1 : Rat))) = N3.frac (-32485896230738713851154650310881) (43152698935845411896730583040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9840368732500000 : Int) * (1629983531949 : Int) * (2157634946792270594836529152 : Int) = (501238718196276699520078125 : Int) * 62795441678965889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G009082Y * q11EdgeS002G009082P03AtanValue.lo) = N3.frac (501238718196276699520078125) (2157634946792270594836529152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43152698935845411896730583040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43152698935845411896730583040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-32485896230738713851154650310881 : Int) * 2157634946792270594836529152 + (501238718196276699520078125 : Int) * 43152698935845411896730583040000) * (43152698935845411896730583040000 : Int) = (-22461121866813179860753087810881 : Int) * 43152698935845411896730583040000 * 2157634946792270594836529152 := rfl
  have hBridge57 : ((q11EdgeS002G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P03AtanValue.lo)) = N3.frac (-22461121866813179860753087810881) (43152698935845411896730583040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((631703617461 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-467808010315 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P03LogValue.hi) - (1 : Rat)) = N3.frac (-467808010315) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78494302098707361250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17261079574338164758692233216000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (138885592013082053559 : Int) * (-467808010315 : Int) * (17261079574338164758692233216000 : Int) = (-12994358492212154185254010892217 : Int) * 78494302098707361250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P03LogValue.hi) - (1 : Rat))) = N3.frac (-12994358492212154185254010892217) (17261079574338164758692233216000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (9840368732500000 : Int) * (1629983531951 : Int) * (2157634946792270594836529152 : Int) = (501238718196891722565859375 : Int) * 62795441678965889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G009082Y * q11EdgeS002G009082P03AtanValue.hi) = N3.frac (501238718196891722565859375) (2157634946792270594836529152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17261079574338164758692233216000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17261079574338164758692233216000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-12994358492212154185254010892217 : Int) * 2157634946792270594836529152 + (501238718196891722565859375 : Int) * 17261079574338164758692233216000) * (17261079574338164758692233216000 : Int) = (-8984448746637020404727135892217 : Int) * 17261079574338164758692233216000 * 2157634946792270594836529152 := rfl
  have hBridge77 : ((q11EdgeS002G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P03AtanValue.hi)) = N3.frac (-8984448746637020404727135892217) (17261079574338164758692233216000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43152698935845411896730583040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-572299422156 : Int) * 43152698935845411896730583040000 ≤ (-22461121866813179860753087810881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1298081455432023244941079609344 rfl
  have hInt80 : (-22461121866813179860753087810881 : Int) * 1099511627776 < ((-572299422156 : Int)+1) * 43152698935845411896730583040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41854617480413388651789503430655 rfl
  have hBridge81 : (rdn ((q11EdgeS002G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P03AtanValue.lo))) = N3.frac (-572299422156) 1099511627776 := root129_rdn_cert (-572299422156 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17261079574338164758692233216000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-572299422150 : Int)-1) * 17261079574338164758692233216000 < (-8984448746637020404727135892217 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11247428641337913998660608196607 rfl
  have hInt84 : (-8984448746637020404727135892217 : Int) * 1099511627776 ≤ (-572299422150 : Int) * 17261079574338164758692233216000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6013650933000250760031625019392 rfl
  have hBridge85 : (rup ((q11EdgeS002G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P03AtanValue.hi))) = N3.frac (-572299422150) 1099511627776 := root129_rup_cert (-572299422150 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G009082P03.g.lo = N3.frac (-143074855539) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-572299422156 : Int) * 274877906944 = (-143074855539 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P03AtanValue.lo))) = q11EdgeS002G009082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G009082P03.g.hi = N3.frac (-286149711075) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-572299422150 : Int) * 549755813888 = (-286149711075 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P03AtanValue.hi))) = q11EdgeS002G009082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G009082P03.l.lo = N3.frac (315851808729) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (315851808729 : Int) * 549755813888 = (315851808729 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P03LogValue.lo) = q11EdgeS002G009082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G009082P03.l.hi = N3.frac (631703617461) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (631703617461 : Int) * 1099511627776 = (631703617461 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P03LogValue.hi) = q11EdgeS002G009082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G009082P03.a.lo = N3.frac (1629983531949) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1629983531949 : Int) * 1099511627776 = (1629983531949 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G009082P03AtanValue.lo = q11EdgeS002G009082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G009082P03.a.hi = N3.frac (1629983531951) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1629983531951 : Int) * 1099511627776 = (1629983531951 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G009082P03AtanValue.hi = q11EdgeS002G009082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G009082P03_exact : edge (q11EdgeS002G009082X - pinnedEdge 3) q11EdgeS002G009082Y = q11EdgeS002G009082P03 := by
  rw [q11EdgeS002G009082P03U_exact]
  exact q11EdgeS002G009082P03AtU_exact

end Li2Lean.P0.Q11Data
end
