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
def q11EdgeS002G009082P05U : Rat := ((238524032976810426493 : Rat) / 156988604197414722500)
def q11EdgeS002G009082P05LogArgument : Rat := ((57498919662469820661135131357436556279049 : Rat) / 24645421847852539427617352659752006250000)
def q11EdgeS002G009082P05AtanArgument : Rat := ((238524032976810426493 : Rat) / 24600921831250000000)
theorem q11EdgeS002G009082P05U_exact : q11EdgeS002G009082X - pinnedEdge 5 = q11EdgeS002G009082P05U := by
  have hBridge1 : q11EdgeS002G009082X = N3.frac (751778123299096617361) (313977208394829445000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156988604197414722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751778123299096617361 : Int) * 32 - (28 : Int) * 313977208394829445000) * (156988604197414722500 : Int) = (238524032976810426493 : Int) * 313977208394829445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G009082X - pinnedEdge 5) = N3.frac (238524032976810426493) (156988604197414722500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G009082P05U = N3.frac (238524032976810426493) (156988604197414722500) := rfl
  have hInt9 : (156988604197414722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156988604197414722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (238524032976810426493 : Int) * 156988604197414722500 = (238524032976810426493 : Int) * 156988604197414722500 := rfl
  have hBridge12 : (q11EdgeS002G009082X - pinnedEdge 5) = q11EdgeS002G009082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G009082P05LogArgument_exact : q11EdgeS002G009082P05U ^ 2 + q11EdgeS002G009082Y ^ 2 = q11EdgeS002G009082P05LogArgument := by
  have hBridge1 : q11EdgeS002G009082P05U = N3.frac (238524032976810426493) (156988604197414722500) := rfl
  have hInt2 : (156988604197414722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156988604197414722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24645421847852539427617352659752006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (238524032976810426493 : Int) * (238524032976810426493 : Int) * (24645421847852539427617352659752006250000 : Int) = (56893714307522547807658568857436556279049 : Int) * 156988604197414722500 * 156988604197414722500 := rfl
  have hBridge6 : (q11EdgeS002G009082P05U * q11EdgeS002G009082P05U) = N3.frac (56893714307522547807658568857436556279049) (24645421847852539427617352659752006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P05U ^ 2) = (q11EdgeS002G009082P05U * q11EdgeS002G009082P05U) := pow_two q11EdgeS002G009082P05U
  have hBridge8 : (q11EdgeS002G009082P05U ^ 2) = N3.frac (56893714307522547807658568857436556279049) (24645421847852539427617352659752006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
  have hInt10 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3943267495656406308418776425560321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9840368732500000 : Int) * (9840368732500000 : Int) * (3943267495656406308418776425560321 : Int) = (96832856791563656556250000000000 : Int) * 62795441678965889 * 62795441678965889 := rfl
  have hBridge14 : (q11EdgeS002G009082Y * q11EdgeS002G009082Y) = N3.frac (96832856791563656556250000000000) (3943267495656406308418776425560321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G009082Y ^ 2) = (q11EdgeS002G009082Y * q11EdgeS002G009082Y) := pow_two q11EdgeS002G009082Y
  have hBridge16 : (q11EdgeS002G009082Y ^ 2) = N3.frac (96832856791563656556250000000000) (3943267495656406308418776425560321) := hBridge15.trans hBridge14
  have hInt17 : (24645421847852539427617352659752006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3943267495656406308418776425560321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24645421847852539427617352659752006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((56893714307522547807658568857436556279049 : Int) * 3943267495656406308418776425560321 + (96832856791563656556250000000000 : Int) * 24645421847852539427617352659752006250000) * (24645421847852539427617352659752006250000 : Int) = (57498919662469820661135131357436556279049 : Int) * 24645421847852539427617352659752006250000 * 3943267495656406308418776425560321 := rfl
  have hBridge21 : ((q11EdgeS002G009082P05U ^ 2) + (q11EdgeS002G009082Y ^ 2)) = N3.frac (57498919662469820661135131357436556279049) (24645421847852539427617352659752006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G009082P05LogArgument = N3.frac (57498919662469820661135131357436556279049) (24645421847852539427617352659752006250000) := rfl
  have hInt23 : (24645421847852539427617352659752006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24645421847852539427617352659752006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57498919662469820661135131357436556279049 : Int) * 24645421847852539427617352659752006250000 = (57498919662469820661135131357436556279049 : Int) * 24645421847852539427617352659752006250000 := rfl
  have hBridge26 : ((q11EdgeS002G009082P05U ^ 2) + (q11EdgeS002G009082Y ^ 2)) = q11EdgeS002G009082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G009082P05AtanArgument_exact : q11EdgeS002G009082P05U / q11EdgeS002G009082Y = q11EdgeS002G009082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G009082P05U = N3.frac (238524032976810426493) (156988604197414722500) := rfl
  have hBridge2 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
  have hInt3 : (156988604197414722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24600921831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (9840368732500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (238524032976810426493 : Int) * 62795441678965889 * (24600921831250000000 : Int) = (238524032976810426493 : Int) * 156988604197414722500 * (9840368732500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G009082P05U / q11EdgeS002G009082Y) = N3.frac (238524032976810426493) (24600921831250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G009082P05AtanArgument = N3.frac (238524032976810426493) (24600921831250000000) := rfl
  have hInt10 : (24600921831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24600921831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (238524032976810426493 : Int) * 24600921831250000000 = (238524032976810426493 : Int) * 24600921831250000000 := rfl
  have hBridge13 : (q11EdgeS002G009082P05U / q11EdgeS002G009082Y) = q11EdgeS002G009082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G009082P05LogK : Int := 1
def q11EdgeS002G009082P05LogDown : Rat := ((320651494341 : Rat) / 274877906944)
def q11EdgeS002G009082P05LogUp : Rat := ((1282605977365 : Rat) / 1099511627776)
def q11EdgeS002G009082P05LogY : Rat := ((45773587397 : Rat) / 595529401285)
theorem q11EdgeS002G009082P05LogK_exact : logRed q11EdgeS002G009082P05LogArgument = q11EdgeS002G009082P05LogK := by
  have hBridge1 : q11EdgeS002G009082P05LogArgument = N3.frac (57498919662469820661135131357436556279049) (24645421847852539427617352659752006250000) := rfl
  have hInt2 : (24645421847852539427617352659752006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8866011741412549117509647537879705306551 : Int) * 57498919662469820661135131357436556279049 + (20684819273662144656750869418375988309191 : Int) * 24645421847852539427617352659752006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G009082P05LogArgument.num = (57498919662469820661135131357436556279049 : Int) ∧ q11EdgeS002G009082P05LogArgument.den = (24645421847852539427617352659752006250000 : Nat) := N3.canonical hInt2 (-8866011741412549117509647537879705306551) (20684819273662144656750869418375988309191) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 57498919662469820661135131357436556279049 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (57498919662469820661135131357436556279049 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 57498919662469820661135131357436556279049 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24645421847852539427617352659752006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24645421847852539427617352659752006250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24645421847852539427617352659752006250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (24645421847852539427617352659752006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (49290843695705078855234705319504012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57498919662469820661135131357436556279049 : Int) * 1 * (49290843695705078855234705319504012500000 : Int) = (57498919662469820661135131357436556279049 : Int) * 24645421847852539427617352659752006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G009082P05LogArgument / pow2z (1 : Int)) = N3.frac (57498919662469820661135131357436556279049) (49290843695705078855234705319504012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (49290843695705078855234705319504012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49290843695705078855234705319504012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (57498919662469820661135131357436556279049 : Int) * 3 ≤ (4 : Int) * 49290843695705078855234705319504012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24666615795410853437533427205706381162853 rfl
  have hBridge42 : (q11EdgeS002G009082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (49290843695705078855234705319504012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49290843695705078855234705319504012499999 rfl
  have hInt45 : (2 : Int) * 49290843695705078855234705319504012500000 ≤ (57498919662469820661135131357436556279049 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73915071595999304272935983433301643837147 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G009082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G009082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G009082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 57498919662469820661135131357436556279049 : Int) - (Nat.log2 24645421847852539427617352659752006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G009082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G009082P05LogDown_exact : rdn (q11EdgeS002G009082P05LogArgument / pow2z q11EdgeS002G009082P05LogK) = q11EdgeS002G009082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G009082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G009082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G009082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P05LogArgument = N3.frac (57498919662469820661135131357436556279049) (24645421847852539427617352659752006250000) := rfl
  have hInt10 : (24645421847852539427617352659752006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49290843695705078855234705319504012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57498919662469820661135131357436556279049 : Int) * 1 * (49290843695705078855234705319504012500000 : Int) = (57498919662469820661135131357436556279049 : Int) * 24645421847852539427617352659752006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P05LogArgument / pow2z q11EdgeS002G009082P05LogK) = N3.frac (57498919662469820661135131357436556279049) (49290843695705078855234705319504012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49290843695705078855234705319504012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1282605977364 : Int) * 49290843695705078855234705319504012500000 ≤ (57498919662469820661135131357436556279049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17674537382485294779674632742826625265024 rfl
  have hInt18 : (57498919662469820661135131357436556279049 : Int) * 1099511627776 < ((1282605977364 : Int)+1) * 49290843695705078855234705319504012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31616306313219784075560072576677387234975 rfl
  have hBridge19 : (rdn (q11EdgeS002G009082P05LogArgument / pow2z q11EdgeS002G009082P05LogK)) = N3.frac (1282605977364) 1099511627776 := root129_rdn_cert (1282605977364 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G009082P05LogDown = N3.frac (320651494341) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1282605977364 : Int) * 274877906944 = (320651494341 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G009082P05LogArgument / pow2z q11EdgeS002G009082P05LogK)) = q11EdgeS002G009082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G009082P05LogUp_exact : rup (q11EdgeS002G009082P05LogArgument / pow2z q11EdgeS002G009082P05LogK) = q11EdgeS002G009082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G009082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G009082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G009082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P05LogArgument = N3.frac (57498919662469820661135131357436556279049) (24645421847852539427617352659752006250000) := rfl
  have hInt10 : (24645421847852539427617352659752006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49290843695705078855234705319504012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57498919662469820661135131357436556279049 : Int) * 1 * (49290843695705078855234705319504012500000 : Int) = (57498919662469820661135131357436556279049 : Int) * 24645421847852539427617352659752006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P05LogArgument / pow2z q11EdgeS002G009082P05LogK) = N3.frac (57498919662469820661135131357436556279049) (49290843695705078855234705319504012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49290843695705078855234705319504012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1282605977365 : Int)-1) * 49290843695705078855234705319504012500000 < (57498919662469820661135131357436556279049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17674537382485294779674632742826625265023 rfl
  have hInt18 : (57498919662469820661135131357436556279049 : Int) * 1099511627776 ≤ (1282605977365 : Int) * 49290843695705078855234705319504012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31616306313219784075560072576677387234976 rfl
  have hBridge19 : (rup (q11EdgeS002G009082P05LogArgument / pow2z q11EdgeS002G009082P05LogK)) = N3.frac (1282605977365) 1099511627776 := root129_rup_cert (1282605977365 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G009082P05LogUp = N3.frac (1282605977365) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1282605977365 : Int) * 1099511627776 = (1282605977365 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G009082P05LogArgument / pow2z q11EdgeS002G009082P05LogK)) = q11EdgeS002G009082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G009082P05LogY_exact : logCoordinate q11EdgeS002G009082P05LogDown = q11EdgeS002G009082P05LogY := by
  have hBridge1 : q11EdgeS002G009082P05LogDown = N3.frac (320651494341) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((320651494341 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (45773587397 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G009082P05LogDown - (1 : Rat)) = N3.frac (45773587397) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((320651494341 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (595529401285 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G009082P05LogDown + (1 : Rat)) = N3.frac (595529401285) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45773587397 : Int) * 274877906944 * (595529401285 : Int) = (45773587397 : Int) * 274877906944 * (595529401285 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G009082P05LogDown - (1 : Rat)) / (q11EdgeS002G009082P05LogDown + (1 : Rat))) = N3.frac (45773587397) (595529401285) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G009082P05LogDown = ((q11EdgeS002G009082P05LogDown - (1 : Rat)) / (q11EdgeS002G009082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G009082P05LogDown = N3.frac (45773587397) (595529401285) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G009082P05LogY = N3.frac (45773587397) (595529401285) := rfl
  have hInt23 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45773587397 : Int) * 595529401285 = (45773587397 : Int) * 595529401285 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G009082P05LogDown = q11EdgeS002G009082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G009082P05LogH0 : Rat := ((556576292827666204914502180575533671088891224766233521716423778682889516790968691658399781607872398831311737143790902916 : Rat) / 555478519414041515481825460738773790435722666013578036731945775657721967597963056483530019052370328855442794137216796875)
def q11EdgeS002G009082P05LogH1 : Rat := ((523941510117760978552558244010676614477109663833725077207364092656652427358971614534854264386849 : Rat) / 1566249171675423503125117827232622109457655537352129214806928891688409563294894547827445038671875)
def q11EdgeS002G009082P05LogH2 : Rat := ((886995989296971395594626902999043128138650673723597155904191540167432736 : Rat) / 4416258022653502611295819025525504146070508077666305652732715454519546875)
def q11EdgeS002G009082P05LogH3 : Rat := ((1787107051922666638818011039862062135067807312329 : Rat) / 12452255538490483725131938045335762458370756061875)
def q11EdgeS002G009082P05LogH4 : Rat := ((3920064937472293331283956 : Rat) / 35110871511692185405471275)
def q11EdgeS002G009082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G009082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G009082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G009082P05LogP1 : Rat := ((2095221303190797235609 : Rat) / 354655267794870559651225)
def q11EdgeS002G009082P05LogP2 : Rat := ((4389952309344542674239377542170036257600881 : Rat) / 125780358974651350758908465104401640993644000625)
def q11EdgeS002G009082P05LogP3 : Rat := ((9197921598530322542937217508789646266986681283749490909242971529 : Rat) / 44608666895489925366624434601267718647176849269356622754875913682015625)
def q11EdgeS002G009082P05LogP4 : Rat := ((19271681278319483297771090174316212912344338410205346215811255750527917161645891976161 : Rat) / 15820698703792156597223412396289112216743995326789183987948776683721308720150449978055000390625)
def q11EdgeS002G009082P05LogP5 : Rat := ((40378437162638236958883757309101283748765324864008564796047356407696902257807398547711881147385552928317049 : Rat) / 5610894135495368843250762229684583741774976424379576128605512885431535026242051075591212313660306352075179738759765625)
def q11EdgeS002G009082P05LogP6 : Rat := ((84601761732710603947458272563787481384008582078243863386061939363825493270107801229319517566657441464970239599321694885904597841 : Rat) / 1989933162192778775991560334256189698354512423240374091133238437548970847027518962193688791181101595545757159471516859695404669426562744140625)
theorem q11EdgeS002G009082P05LogH6_exact : hsum (q11EdgeS002G009082P05LogY ^ 2) 6 0 = q11EdgeS002G009082P05LogH6 := by
  have hBridge1 : q11EdgeS002G009082P05LogY = N3.frac (45773587397) (595529401285) := rfl
  have hInt2 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45773587397 : Int) * (45773587397 : Int) * (354655267794870559651225 : Int) = (2095221303190797235609 : Int) * 595529401285 * 595529401285 := rfl
  have hBridge6 : (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogY) = N3.frac (2095221303190797235609) (354655267794870559651225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P05LogY ^ 2) = (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogY) := pow_two q11EdgeS002G009082P05LogY
  have hBridge8 : (q11EdgeS002G009082P05LogY ^ 2) = N3.frac (2095221303190797235609) (354655267794870559651225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G009082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G009082P05LogH5_exact : hsum (q11EdgeS002G009082P05LogY ^ 2) 5 1 = q11EdgeS002G009082P05LogH5 := by
  have hBridge1 : q11EdgeS002G009082P05LogY = N3.frac (45773587397) (595529401285) := rfl
  have hInt2 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45773587397 : Int) * (45773587397 : Int) * (354655267794870559651225 : Int) = (2095221303190797235609 : Int) * 595529401285 * 595529401285 := rfl
  have hBridge6 : (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogY) = N3.frac (2095221303190797235609) (354655267794870559651225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P05LogY ^ 2) = (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogY) := pow_two q11EdgeS002G009082P05LogY
  have hBridge8 : (q11EdgeS002G009082P05LogY ^ 2) = N3.frac (2095221303190797235609) (354655267794870559651225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2095221303190797235609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 354655267794870559651225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G009082P05LogY ^ 2) * q11EdgeS002G009082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G009082P05LogY ^ 2) * q11EdgeS002G009082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G009082P05LogY ^ 2) * q11EdgeS002G009082P05LogH6)) = q11EdgeS002G009082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P05LogY ^ 2) 5 0 q11EdgeS002G009082P05LogH6 q11EdgeS002G009082P05LogH5 q11EdgeS002G009082P05LogH6_exact hBridge32
theorem q11EdgeS002G009082P05LogH4_exact : hsum (q11EdgeS002G009082P05LogY ^ 2) 4 2 = q11EdgeS002G009082P05LogH4 := by
  have hBridge1 : q11EdgeS002G009082P05LogY = N3.frac (45773587397) (595529401285) := rfl
  have hInt2 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45773587397 : Int) * (45773587397 : Int) * (354655267794870559651225 : Int) = (2095221303190797235609 : Int) * 595529401285 * 595529401285 := rfl
  have hBridge6 : (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogY) = N3.frac (2095221303190797235609) (354655267794870559651225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P05LogY ^ 2) = (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogY) := pow_two q11EdgeS002G009082P05LogY
  have hBridge8 : (q11EdgeS002G009082P05LogY ^ 2) = N3.frac (2095221303190797235609) (354655267794870559651225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P05LogH4 = N3.frac (3920064937472293331283956) (35110871511692185405471275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3901207945743576156163475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2095221303190797235609 : Int) * (1 : Int) * (3901207945743576156163475 : Int) = (2095221303190797235609 : Int) * 354655267794870559651225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G009082P05LogY ^ 2) * q11EdgeS002G009082P05LogH5) = N3.frac (2095221303190797235609) (3901207945743576156163475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3901207945743576156163475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35110871511692185405471275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3901207945743576156163475 + (2095221303190797235609 : Int) * 9) * (35110871511692185405471275 : Int) = (3920064937472293331283956 : Int) * 9 * 3901207945743576156163475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G009082P05LogY ^ 2) * q11EdgeS002G009082P05LogH5)) = N3.frac (3920064937472293331283956) (35110871511692185405471275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35110871511692185405471275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35110871511692185405471275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3920064937472293331283956 : Int) * 35110871511692185405471275 = (3920064937472293331283956 : Int) * 35110871511692185405471275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G009082P05LogY ^ 2) * q11EdgeS002G009082P05LogH5)) = q11EdgeS002G009082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P05LogY ^ 2) 4 1 q11EdgeS002G009082P05LogH5 q11EdgeS002G009082P05LogH4 q11EdgeS002G009082P05LogH5_exact hBridge32
theorem q11EdgeS002G009082P05LogH3_exact : hsum (q11EdgeS002G009082P05LogY ^ 2) 3 3 = q11EdgeS002G009082P05LogH3 := by
  have hBridge1 : q11EdgeS002G009082P05LogY = N3.frac (45773587397) (595529401285) := rfl
  have hInt2 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45773587397 : Int) * (45773587397 : Int) * (354655267794870559651225 : Int) = (2095221303190797235609 : Int) * 595529401285 * 595529401285 := rfl
  have hBridge6 : (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogY) = N3.frac (2095221303190797235609) (354655267794870559651225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P05LogY ^ 2) = (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogY) := pow_two q11EdgeS002G009082P05LogY
  have hBridge8 : (q11EdgeS002G009082P05LogY ^ 2) = N3.frac (2095221303190797235609) (354655267794870559651225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P05LogH3 = N3.frac (1787107051922666638818011039862062135067807312329) (12452255538490483725131938045335762458370756061875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P05LogH4 = N3.frac (3920064937472293331283956) (35110871511692185405471275) := rfl
  have hInt19 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35110871511692185405471275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12452255538490483725131938045335762458370756061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2095221303190797235609 : Int) * (3920064937472293331283956 : Int) * (12452255538490483725131938045335762458370756061875 : Int) = (8213403566883249513448461956953212443413589204 : Int) * 354655267794870559651225 * 35110871511692185405471275 := rfl
  have hBridge23 : ((q11EdgeS002G009082P05LogY ^ 2) * q11EdgeS002G009082P05LogH4) = N3.frac (8213403566883249513448461956953212443413589204) (12452255538490483725131938045335762458370756061875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12452255538490483725131938045335762458370756061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12452255538490483725131938045335762458370756061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12452255538490483725131938045335762458370756061875 + (8213403566883249513448461956953212443413589204 : Int) * 7) * (12452255538490483725131938045335762458370756061875 : Int) = (1787107051922666638818011039862062135067807312329 : Int) * 7 * 12452255538490483725131938045335762458370756061875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G009082P05LogY ^ 2) * q11EdgeS002G009082P05LogH4)) = N3.frac (1787107051922666638818011039862062135067807312329) (12452255538490483725131938045335762458370756061875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12452255538490483725131938045335762458370756061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12452255538490483725131938045335762458370756061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1787107051922666638818011039862062135067807312329 : Int) * 12452255538490483725131938045335762458370756061875 = (1787107051922666638818011039862062135067807312329 : Int) * 12452255538490483725131938045335762458370756061875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G009082P05LogY ^ 2) * q11EdgeS002G009082P05LogH4)) = q11EdgeS002G009082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P05LogY ^ 2) 3 2 q11EdgeS002G009082P05LogH4 q11EdgeS002G009082P05LogH3 q11EdgeS002G009082P05LogH4_exact hBridge32
theorem q11EdgeS002G009082P05LogH2_exact : hsum (q11EdgeS002G009082P05LogY ^ 2) 2 4 = q11EdgeS002G009082P05LogH2 := by
  have hBridge1 : q11EdgeS002G009082P05LogY = N3.frac (45773587397) (595529401285) := rfl
  have hInt2 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45773587397 : Int) * (45773587397 : Int) * (354655267794870559651225 : Int) = (2095221303190797235609 : Int) * 595529401285 * 595529401285 := rfl
  have hBridge6 : (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogY) = N3.frac (2095221303190797235609) (354655267794870559651225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P05LogY ^ 2) = (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogY) := pow_two q11EdgeS002G009082P05LogY
  have hBridge8 : (q11EdgeS002G009082P05LogY ^ 2) = N3.frac (2095221303190797235609) (354655267794870559651225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P05LogH2 = N3.frac (886995989296971395594626902999043128138650673723597155904191540167432736) (4416258022653502611295819025525504146070508077666305652732715454519546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P05LogH3 = N3.frac (1787107051922666638818011039862062135067807312329) (12452255538490483725131938045335762458370756061875) := rfl
  have hInt19 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12452255538490483725131938045335762458370756061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4416258022653502611295819025525504146070508077666305652732715454519546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2095221303190797235609 : Int) * (1787107051922666638818011039862062135067807312329 : Int) * (4416258022653502611295819025525504146070508077666305652732715454519546875 : Int) = (3744384766270873335463097893942298924549058190336025357648449263523361 : Int) * 354655267794870559651225 * 12452255538490483725131938045335762458370756061875 := rfl
  have hBridge23 : ((q11EdgeS002G009082P05LogY ^ 2) * q11EdgeS002G009082P05LogH3) = N3.frac (3744384766270873335463097893942298924549058190336025357648449263523361) (4416258022653502611295819025525504146070508077666305652732715454519546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4416258022653502611295819025525504146070508077666305652732715454519546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4416258022653502611295819025525504146070508077666305652732715454519546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4416258022653502611295819025525504146070508077666305652732715454519546875 + (3744384766270873335463097893942298924549058190336025357648449263523361 : Int) * 5) * (4416258022653502611295819025525504146070508077666305652732715454519546875 : Int) = (886995989296971395594626902999043128138650673723597155904191540167432736 : Int) * 5 * 4416258022653502611295819025525504146070508077666305652732715454519546875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G009082P05LogY ^ 2) * q11EdgeS002G009082P05LogH3)) = N3.frac (886995989296971395594626902999043128138650673723597155904191540167432736) (4416258022653502611295819025525504146070508077666305652732715454519546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4416258022653502611295819025525504146070508077666305652732715454519546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4416258022653502611295819025525504146070508077666305652732715454519546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (886995989296971395594626902999043128138650673723597155904191540167432736 : Int) * 4416258022653502611295819025525504146070508077666305652732715454519546875 = (886995989296971395594626902999043128138650673723597155904191540167432736 : Int) * 4416258022653502611295819025525504146070508077666305652732715454519546875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G009082P05LogY ^ 2) * q11EdgeS002G009082P05LogH3)) = q11EdgeS002G009082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P05LogY ^ 2) 2 3 q11EdgeS002G009082P05LogH3 q11EdgeS002G009082P05LogH2 q11EdgeS002G009082P05LogH3_exact hBridge32
theorem q11EdgeS002G009082P05LogH1_exact : hsum (q11EdgeS002G009082P05LogY ^ 2) 1 5 = q11EdgeS002G009082P05LogH1 := by
  have hBridge1 : q11EdgeS002G009082P05LogY = N3.frac (45773587397) (595529401285) := rfl
  have hInt2 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45773587397 : Int) * (45773587397 : Int) * (354655267794870559651225 : Int) = (2095221303190797235609 : Int) * 595529401285 * 595529401285 := rfl
  have hBridge6 : (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogY) = N3.frac (2095221303190797235609) (354655267794870559651225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P05LogY ^ 2) = (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogY) := pow_two q11EdgeS002G009082P05LogY
  have hBridge8 : (q11EdgeS002G009082P05LogY ^ 2) = N3.frac (2095221303190797235609) (354655267794870559651225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P05LogH1 = N3.frac (523941510117760978552558244010676614477109663833725077207364092656652427358971614534854264386849) (1566249171675423503125117827232622109457655537352129214806928891688409563294894547827445038671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P05LogH2 = N3.frac (886995989296971395594626902999043128138650673723597155904191540167432736) (4416258022653502611295819025525504146070508077666305652732715454519546875) := rfl
  have hInt19 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4416258022653502611295819025525504146070508077666305652732715454519546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1566249171675423503125117827232622109457655537352129214806928891688409563294894547827445038671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2095221303190797235609 : Int) * (886995989296971395594626902999043128138650673723597155904191540167432736 : Int) * (1566249171675423503125117827232622109457655537352129214806928891688409563294894547827445038671875 : Int) = (1858452892619810844185634933135911324557818049682005605054462093849239594006765259039251496224 : Int) * 354655267794870559651225 * 4416258022653502611295819025525504146070508077666305652732715454519546875 := rfl
  have hBridge23 : ((q11EdgeS002G009082P05LogY ^ 2) * q11EdgeS002G009082P05LogH2) = N3.frac (1858452892619810844185634933135911324557818049682005605054462093849239594006765259039251496224) (1566249171675423503125117827232622109457655537352129214806928891688409563294894547827445038671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1566249171675423503125117827232622109457655537352129214806928891688409563294894547827445038671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1566249171675423503125117827232622109457655537352129214806928891688409563294894547827445038671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1566249171675423503125117827232622109457655537352129214806928891688409563294894547827445038671875 + (1858452892619810844185634933135911324557818049682005605054462093849239594006765259039251496224 : Int) * 3) * (1566249171675423503125117827232622109457655537352129214806928891688409563294894547827445038671875 : Int) = (523941510117760978552558244010676614477109663833725077207364092656652427358971614534854264386849 : Int) * 3 * 1566249171675423503125117827232622109457655537352129214806928891688409563294894547827445038671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G009082P05LogY ^ 2) * q11EdgeS002G009082P05LogH2)) = N3.frac (523941510117760978552558244010676614477109663833725077207364092656652427358971614534854264386849) (1566249171675423503125117827232622109457655537352129214806928891688409563294894547827445038671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1566249171675423503125117827232622109457655537352129214806928891688409563294894547827445038671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1566249171675423503125117827232622109457655537352129214806928891688409563294894547827445038671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (523941510117760978552558244010676614477109663833725077207364092656652427358971614534854264386849 : Int) * 1566249171675423503125117827232622109457655537352129214806928891688409563294894547827445038671875 = (523941510117760978552558244010676614477109663833725077207364092656652427358971614534854264386849 : Int) * 1566249171675423503125117827232622109457655537352129214806928891688409563294894547827445038671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G009082P05LogY ^ 2) * q11EdgeS002G009082P05LogH2)) = q11EdgeS002G009082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P05LogY ^ 2) 1 4 q11EdgeS002G009082P05LogH2 q11EdgeS002G009082P05LogH1 q11EdgeS002G009082P05LogH2_exact hBridge32
theorem q11EdgeS002G009082P05LogH0_exact : hsum (q11EdgeS002G009082P05LogY ^ 2) 0 6 = q11EdgeS002G009082P05LogH0 := by
  have hBridge1 : q11EdgeS002G009082P05LogY = N3.frac (45773587397) (595529401285) := rfl
  have hInt2 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45773587397 : Int) * (45773587397 : Int) * (354655267794870559651225 : Int) = (2095221303190797235609 : Int) * 595529401285 * 595529401285 := rfl
  have hBridge6 : (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogY) = N3.frac (2095221303190797235609) (354655267794870559651225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P05LogY ^ 2) = (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogY) := pow_two q11EdgeS002G009082P05LogY
  have hBridge8 : (q11EdgeS002G009082P05LogY ^ 2) = N3.frac (2095221303190797235609) (354655267794870559651225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P05LogH0 = N3.frac (556576292827666204914502180575533671088891224766233521716423778682889516790968691658399781607872398831311737143790902916) (555478519414041515481825460738773790435722666013578036731945775657721967597963056483530019052370328855442794137216796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P05LogH1 = N3.frac (523941510117760978552558244010676614477109663833725077207364092656652427358971614534854264386849) (1566249171675423503125117827232622109457655537352129214806928891688409563294894547827445038671875) := rfl
  have hInt19 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1566249171675423503125117827232622109457655537352129214806928891688409563294894547827445038671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (555478519414041515481825460738773790435722666013578036731945775657721967597963056483530019052370328855442794137216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2095221303190797235609 : Int) * (523941510117760978552558244010676614477109663833725077207364092656652427358971614534854264386849 : Int) * (555478519414041515481825460738773790435722666013578036731945775657721967597963056483530019052370328855442794137216796875 : Int) = (1097773413624689432676719836759880653168558752655484984478003025167549193005635174869762555502069975868943006574106041 : Int) * 354655267794870559651225 * 1566249171675423503125117827232622109457655537352129214806928891688409563294894547827445038671875 := rfl
  have hBridge23 : ((q11EdgeS002G009082P05LogY ^ 2) * q11EdgeS002G009082P05LogH1) = N3.frac (1097773413624689432676719836759880653168558752655484984478003025167549193005635174869762555502069975868943006574106041) (555478519414041515481825460738773790435722666013578036731945775657721967597963056483530019052370328855442794137216796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (555478519414041515481825460738773790435722666013578036731945775657721967597963056483530019052370328855442794137216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (555478519414041515481825460738773790435722666013578036731945775657721967597963056483530019052370328855442794137216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 555478519414041515481825460738773790435722666013578036731945775657721967597963056483530019052370328855442794137216796875 + (1097773413624689432676719836759880653168558752655484984478003025167549193005635174869762555502069975868943006574106041 : Int) * 1) * (555478519414041515481825460738773790435722666013578036731945775657721967597963056483530019052370328855442794137216796875 : Int) = (556576292827666204914502180575533671088891224766233521716423778682889516790968691658399781607872398831311737143790902916 : Int) * 1 * 555478519414041515481825460738773790435722666013578036731945775657721967597963056483530019052370328855442794137216796875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G009082P05LogY ^ 2) * q11EdgeS002G009082P05LogH1)) = N3.frac (556576292827666204914502180575533671088891224766233521716423778682889516790968691658399781607872398831311737143790902916) (555478519414041515481825460738773790435722666013578036731945775657721967597963056483530019052370328855442794137216796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (555478519414041515481825460738773790435722666013578036731945775657721967597963056483530019052370328855442794137216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (555478519414041515481825460738773790435722666013578036731945775657721967597963056483530019052370328855442794137216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (556576292827666204914502180575533671088891224766233521716423778682889516790968691658399781607872398831311737143790902916 : Int) * 555478519414041515481825460738773790435722666013578036731945775657721967597963056483530019052370328855442794137216796875 = (556576292827666204914502180575533671088891224766233521716423778682889516790968691658399781607872398831311737143790902916 : Int) * 555478519414041515481825460738773790435722666013578036731945775657721967597963056483530019052370328855442794137216796875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G009082P05LogY ^ 2) * q11EdgeS002G009082P05LogH1)) = q11EdgeS002G009082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P05LogY ^ 2) 0 5 q11EdgeS002G009082P05LogH1 q11EdgeS002G009082P05LogH0 q11EdgeS002G009082P05LogH1_exact hBridge32
theorem q11EdgeS002G009082P05LogP0_exact : (q11EdgeS002G009082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G009082P05LogP0 := by
  have hBridge1 : q11EdgeS002G009082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G009082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G009082P05LogP1_exact : (q11EdgeS002G009082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G009082P05LogP1 := by
  have hBridge1 : q11EdgeS002G009082P05LogP1 = N3.frac (2095221303190797235609) (354655267794870559651225) := rfl
  have hBridge2 : q11EdgeS002G009082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G009082P05LogY = N3.frac (45773587397) (595529401285) := rfl
  have hInt4 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45773587397 : Int) * (45773587397 : Int) * (354655267794870559651225 : Int) = (2095221303190797235609 : Int) * 595529401285 * 595529401285 := rfl
  have hBridge8 : (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogY) = N3.frac (2095221303190797235609) (354655267794870559651225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P05LogY ^ 2) = (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogY) := pow_two q11EdgeS002G009082P05LogY
  have hBridge10 : (q11EdgeS002G009082P05LogY ^ 2) = N3.frac (2095221303190797235609) (354655267794870559651225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2095221303190797235609 : Int) * (354655267794870559651225 : Int) = (2095221303190797235609 : Int) * 1 * 354655267794870559651225 := rfl
  have hBridge15 : (q11EdgeS002G009082P05LogP0 * (q11EdgeS002G009082P05LogY ^ 2)) = N3.frac (2095221303190797235609) (354655267794870559651225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2095221303190797235609 : Int) * 354655267794870559651225 = (2095221303190797235609 : Int) * 354655267794870559651225 := rfl
  have hBridge19 : (q11EdgeS002G009082P05LogP0 * (q11EdgeS002G009082P05LogY ^ 2)) = q11EdgeS002G009082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P05LogY ^ 2) 0 q11EdgeS002G009082P05LogP0 q11EdgeS002G009082P05LogP1 q11EdgeS002G009082P05LogP0_exact hBridge19
theorem q11EdgeS002G009082P05LogP2_exact : (q11EdgeS002G009082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G009082P05LogP2 := by
  have hBridge1 : q11EdgeS002G009082P05LogP2 = N3.frac (4389952309344542674239377542170036257600881) (125780358974651350758908465104401640993644000625) := rfl
  have hBridge2 : q11EdgeS002G009082P05LogP1 = N3.frac (2095221303190797235609) (354655267794870559651225) := rfl
  have hBridge3 : q11EdgeS002G009082P05LogY = N3.frac (45773587397) (595529401285) := rfl
  have hInt4 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45773587397 : Int) * (45773587397 : Int) * (354655267794870559651225 : Int) = (2095221303190797235609 : Int) * 595529401285 * 595529401285 := rfl
  have hBridge8 : (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogY) = N3.frac (2095221303190797235609) (354655267794870559651225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P05LogY ^ 2) = (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogY) := pow_two q11EdgeS002G009082P05LogY
  have hBridge10 : (q11EdgeS002G009082P05LogY ^ 2) = N3.frac (2095221303190797235609) (354655267794870559651225) := hBridge9.trans hBridge8
  have hInt11 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (125780358974651350758908465104401640993644000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2095221303190797235609 : Int) * (2095221303190797235609 : Int) * (125780358974651350758908465104401640993644000625 : Int) = (4389952309344542674239377542170036257600881 : Int) * 354655267794870559651225 * 354655267794870559651225 := rfl
  have hBridge15 : (q11EdgeS002G009082P05LogP1 * (q11EdgeS002G009082P05LogY ^ 2)) = N3.frac (4389952309344542674239377542170036257600881) (125780358974651350758908465104401640993644000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (125780358974651350758908465104401640993644000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (125780358974651350758908465104401640993644000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4389952309344542674239377542170036257600881 : Int) * 125780358974651350758908465104401640993644000625 = (4389952309344542674239377542170036257600881 : Int) * 125780358974651350758908465104401640993644000625 := rfl
  have hBridge19 : (q11EdgeS002G009082P05LogP1 * (q11EdgeS002G009082P05LogY ^ 2)) = q11EdgeS002G009082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P05LogY ^ 2) 1 q11EdgeS002G009082P05LogP1 q11EdgeS002G009082P05LogP2 q11EdgeS002G009082P05LogP1_exact hBridge19
theorem q11EdgeS002G009082P05LogP3_exact : (q11EdgeS002G009082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G009082P05LogP3 := by
  have hBridge1 : q11EdgeS002G009082P05LogP3 = N3.frac (9197921598530322542937217508789646266986681283749490909242971529) (44608666895489925366624434601267718647176849269356622754875913682015625) := rfl
  have hBridge2 : q11EdgeS002G009082P05LogP2 = N3.frac (4389952309344542674239377542170036257600881) (125780358974651350758908465104401640993644000625) := rfl
  have hBridge3 : q11EdgeS002G009082P05LogY = N3.frac (45773587397) (595529401285) := rfl
  have hInt4 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45773587397 : Int) * (45773587397 : Int) * (354655267794870559651225 : Int) = (2095221303190797235609 : Int) * 595529401285 * 595529401285 := rfl
  have hBridge8 : (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogY) = N3.frac (2095221303190797235609) (354655267794870559651225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P05LogY ^ 2) = (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogY) := pow_two q11EdgeS002G009082P05LogY
  have hBridge10 : (q11EdgeS002G009082P05LogY ^ 2) = N3.frac (2095221303190797235609) (354655267794870559651225) := hBridge9.trans hBridge8
  have hInt11 : (125780358974651350758908465104401640993644000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44608666895489925366624434601267718647176849269356622754875913682015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4389952309344542674239377542170036257600881 : Int) * (2095221303190797235609 : Int) * (44608666895489925366624434601267718647176849269356622754875913682015625 : Int) = (9197921598530322542937217508789646266986681283749490909242971529 : Int) * 125780358974651350758908465104401640993644000625 * 354655267794870559651225 := rfl
  have hBridge15 : (q11EdgeS002G009082P05LogP2 * (q11EdgeS002G009082P05LogY ^ 2)) = N3.frac (9197921598530322542937217508789646266986681283749490909242971529) (44608666895489925366624434601267718647176849269356622754875913682015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44608666895489925366624434601267718647176849269356622754875913682015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44608666895489925366624434601267718647176849269356622754875913682015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9197921598530322542937217508789646266986681283749490909242971529 : Int) * 44608666895489925366624434601267718647176849269356622754875913682015625 = (9197921598530322542937217508789646266986681283749490909242971529 : Int) * 44608666895489925366624434601267718647176849269356622754875913682015625 := rfl
  have hBridge19 : (q11EdgeS002G009082P05LogP2 * (q11EdgeS002G009082P05LogY ^ 2)) = q11EdgeS002G009082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P05LogY ^ 2) 2 q11EdgeS002G009082P05LogP2 q11EdgeS002G009082P05LogP3 q11EdgeS002G009082P05LogP2_exact hBridge19
theorem q11EdgeS002G009082P05LogP4_exact : (q11EdgeS002G009082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G009082P05LogP4 := by
  have hBridge1 : q11EdgeS002G009082P05LogP4 = N3.frac (19271681278319483297771090174316212912344338410205346215811255750527917161645891976161) (15820698703792156597223412396289112216743995326789183987948776683721308720150449978055000390625) := rfl
  have hBridge2 : q11EdgeS002G009082P05LogP3 = N3.frac (9197921598530322542937217508789646266986681283749490909242971529) (44608666895489925366624434601267718647176849269356622754875913682015625) := rfl
  have hBridge3 : q11EdgeS002G009082P05LogY = N3.frac (45773587397) (595529401285) := rfl
  have hInt4 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45773587397 : Int) * (45773587397 : Int) * (354655267794870559651225 : Int) = (2095221303190797235609 : Int) * 595529401285 * 595529401285 := rfl
  have hBridge8 : (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogY) = N3.frac (2095221303190797235609) (354655267794870559651225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P05LogY ^ 2) = (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogY) := pow_two q11EdgeS002G009082P05LogY
  have hBridge10 : (q11EdgeS002G009082P05LogY ^ 2) = N3.frac (2095221303190797235609) (354655267794870559651225) := hBridge9.trans hBridge8
  have hInt11 : (44608666895489925366624434601267718647176849269356622754875913682015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15820698703792156597223412396289112216743995326789183987948776683721308720150449978055000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9197921598530322542937217508789646266986681283749490909242971529 : Int) * (2095221303190797235609 : Int) * (15820698703792156597223412396289112216743995326789183987948776683721308720150449978055000390625 : Int) = (19271681278319483297771090174316212912344338410205346215811255750527917161645891976161 : Int) * 44608666895489925366624434601267718647176849269356622754875913682015625 * 354655267794870559651225 := rfl
  have hBridge15 : (q11EdgeS002G009082P05LogP3 * (q11EdgeS002G009082P05LogY ^ 2)) = N3.frac (19271681278319483297771090174316212912344338410205346215811255750527917161645891976161) (15820698703792156597223412396289112216743995326789183987948776683721308720150449978055000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15820698703792156597223412396289112216743995326789183987948776683721308720150449978055000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15820698703792156597223412396289112216743995326789183987948776683721308720150449978055000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19271681278319483297771090174316212912344338410205346215811255750527917161645891976161 : Int) * 15820698703792156597223412396289112216743995326789183987948776683721308720150449978055000390625 = (19271681278319483297771090174316212912344338410205346215811255750527917161645891976161 : Int) * 15820698703792156597223412396289112216743995326789183987948776683721308720150449978055000390625 := rfl
  have hBridge19 : (q11EdgeS002G009082P05LogP3 * (q11EdgeS002G009082P05LogY ^ 2)) = q11EdgeS002G009082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P05LogY ^ 2) 3 q11EdgeS002G009082P05LogP3 q11EdgeS002G009082P05LogP4 q11EdgeS002G009082P05LogP3_exact hBridge19
theorem q11EdgeS002G009082P05LogP5_exact : (q11EdgeS002G009082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G009082P05LogP5 := by
  have hBridge1 : q11EdgeS002G009082P05LogP5 = N3.frac (40378437162638236958883757309101283748765324864008564796047356407696902257807398547711881147385552928317049) (5610894135495368843250762229684583741774976424379576128605512885431535026242051075591212313660306352075179738759765625) := rfl
  have hBridge2 : q11EdgeS002G009082P05LogP4 = N3.frac (19271681278319483297771090174316212912344338410205346215811255750527917161645891976161) (15820698703792156597223412396289112216743995326789183987948776683721308720150449978055000390625) := rfl
  have hBridge3 : q11EdgeS002G009082P05LogY = N3.frac (45773587397) (595529401285) := rfl
  have hInt4 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45773587397 : Int) * (45773587397 : Int) * (354655267794870559651225 : Int) = (2095221303190797235609 : Int) * 595529401285 * 595529401285 := rfl
  have hBridge8 : (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogY) = N3.frac (2095221303190797235609) (354655267794870559651225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P05LogY ^ 2) = (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogY) := pow_two q11EdgeS002G009082P05LogY
  have hBridge10 : (q11EdgeS002G009082P05LogY ^ 2) = N3.frac (2095221303190797235609) (354655267794870559651225) := hBridge9.trans hBridge8
  have hInt11 : (15820698703792156597223412396289112216743995326789183987948776683721308720150449978055000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5610894135495368843250762229684583741774976424379576128605512885431535026242051075591212313660306352075179738759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19271681278319483297771090174316212912344338410205346215811255750527917161645891976161 : Int) * (2095221303190797235609 : Int) * (5610894135495368843250762229684583741774976424379576128605512885431535026242051075591212313660306352075179738759765625 : Int) = (40378437162638236958883757309101283748765324864008564796047356407696902257807398547711881147385552928317049 : Int) * 15820698703792156597223412396289112216743995326789183987948776683721308720150449978055000390625 * 354655267794870559651225 := rfl
  have hBridge15 : (q11EdgeS002G009082P05LogP4 * (q11EdgeS002G009082P05LogY ^ 2)) = N3.frac (40378437162638236958883757309101283748765324864008564796047356407696902257807398547711881147385552928317049) (5610894135495368843250762229684583741774976424379576128605512885431535026242051075591212313660306352075179738759765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5610894135495368843250762229684583741774976424379576128605512885431535026242051075591212313660306352075179738759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5610894135495368843250762229684583741774976424379576128605512885431535026242051075591212313660306352075179738759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40378437162638236958883757309101283748765324864008564796047356407696902257807398547711881147385552928317049 : Int) * 5610894135495368843250762229684583741774976424379576128605512885431535026242051075591212313660306352075179738759765625 = (40378437162638236958883757309101283748765324864008564796047356407696902257807398547711881147385552928317049 : Int) * 5610894135495368843250762229684583741774976424379576128605512885431535026242051075591212313660306352075179738759765625 := rfl
  have hBridge19 : (q11EdgeS002G009082P05LogP4 * (q11EdgeS002G009082P05LogY ^ 2)) = q11EdgeS002G009082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P05LogY ^ 2) 4 q11EdgeS002G009082P05LogP4 q11EdgeS002G009082P05LogP5 q11EdgeS002G009082P05LogP4_exact hBridge19
theorem q11EdgeS002G009082P05LogP6_exact : (q11EdgeS002G009082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G009082P05LogP6 := by
  have hBridge1 : q11EdgeS002G009082P05LogP6 = N3.frac (84601761732710603947458272563787481384008582078243863386061939363825493270107801229319517566657441464970239599321694885904597841) (1989933162192778775991560334256189698354512423240374091133238437548970847027518962193688791181101595545757159471516859695404669426562744140625) := rfl
  have hBridge2 : q11EdgeS002G009082P05LogP5 = N3.frac (40378437162638236958883757309101283748765324864008564796047356407696902257807398547711881147385552928317049) (5610894135495368843250762229684583741774976424379576128605512885431535026242051075591212313660306352075179738759765625) := rfl
  have hBridge3 : q11EdgeS002G009082P05LogY = N3.frac (45773587397) (595529401285) := rfl
  have hInt4 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45773587397 : Int) * (45773587397 : Int) * (354655267794870559651225 : Int) = (2095221303190797235609 : Int) * 595529401285 * 595529401285 := rfl
  have hBridge8 : (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogY) = N3.frac (2095221303190797235609) (354655267794870559651225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P05LogY ^ 2) = (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogY) := pow_two q11EdgeS002G009082P05LogY
  have hBridge10 : (q11EdgeS002G009082P05LogY ^ 2) = N3.frac (2095221303190797235609) (354655267794870559651225) := hBridge9.trans hBridge8
  have hInt11 : (5610894135495368843250762229684583741774976424379576128605512885431535026242051075591212313660306352075179738759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1989933162192778775991560334256189698354512423240374091133238437548970847027518962193688791181101595545757159471516859695404669426562744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40378437162638236958883757309101283748765324864008564796047356407696902257807398547711881147385552928317049 : Int) * (2095221303190797235609 : Int) * (1989933162192778775991560334256189698354512423240374091133238437548970847027518962193688791181101595545757159471516859695404669426562744140625 : Int) = (84601761732710603947458272563787481384008582078243863386061939363825493270107801229319517566657441464970239599321694885904597841 : Int) * 5610894135495368843250762229684583741774976424379576128605512885431535026242051075591212313660306352075179738759765625 * 354655267794870559651225 := rfl
  have hBridge15 : (q11EdgeS002G009082P05LogP5 * (q11EdgeS002G009082P05LogY ^ 2)) = N3.frac (84601761732710603947458272563787481384008582078243863386061939363825493270107801229319517566657441464970239599321694885904597841) (1989933162192778775991560334256189698354512423240374091133238437548970847027518962193688791181101595545757159471516859695404669426562744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1989933162192778775991560334256189698354512423240374091133238437548970847027518962193688791181101595545757159471516859695404669426562744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1989933162192778775991560334256189698354512423240374091133238437548970847027518962193688791181101595545757159471516859695404669426562744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84601761732710603947458272563787481384008582078243863386061939363825493270107801229319517566657441464970239599321694885904597841 : Int) * 1989933162192778775991560334256189698354512423240374091133238437548970847027518962193688791181101595545757159471516859695404669426562744140625 = (84601761732710603947458272563787481384008582078243863386061939363825493270107801229319517566657441464970239599321694885904597841 : Int) * 1989933162192778775991560334256189698354512423240374091133238437548970847027518962193688791181101595545757159471516859695404669426562744140625 := rfl
  have hBridge19 : (q11EdgeS002G009082P05LogP5 * (q11EdgeS002G009082P05LogY ^ 2)) = q11EdgeS002G009082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P05LogY ^ 2) 5 q11EdgeS002G009082P05LogP5 q11EdgeS002G009082P05LogP6 q11EdgeS002G009082P05LogP5_exact hBridge19
def q11EdgeS002G009082P05LogPositive : QI := ⟨((931478765637 : Rat) / 1099511627776), ((931478765639 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G009082P05LogPositive_exact : logPos q11EdgeS002G009082P05LogArgument q11EdgeS002G009082P05LogK = q11EdgeS002G009082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G009082P05LogArgument q11EdgeS002G009082P05LogK q11EdgeS002G009082P05LogDown q11EdgeS002G009082P05LogUp q11EdgeS002G009082P05LogY q11EdgeS002G009082P05LogH0 q11EdgeS002G009082P05LogP6 q11EdgeS002G009082P05LogPositive
    q11EdgeS002G009082P05LogDown_exact q11EdgeS002G009082P05LogUp_exact q11EdgeS002G009082P05LogY_exact q11EdgeS002G009082P05LogH0_exact q11EdgeS002G009082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P05LogDown = N3.frac (320651494341) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G009082P05LogUp = N3.frac (1282605977365) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G009082P05LogY = N3.frac (45773587397) (595529401285) := rfl
  have hBridge7 : q11EdgeS002G009082P05LogH0 = N3.frac (556576292827666204914502180575533671088891224766233521716423778682889516790968691658399781607872398831311737143790902916) (555478519414041515481825460738773790435722666013578036731945775657721967597963056483530019052370328855442794137216796875) := rfl
  have hBridge8 : q11EdgeS002G009082P05LogP6 = N3.frac (84601761732710603947458272563787481384008582078243863386061939363825493270107801229319517566657441464970239599321694885904597841) (1989933162192778775991560334256189698354512423240374091133238437548970847027518962193688791181101595545757159471516859695404669426562744140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (320651494341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320651494340 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G009082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (595529401285 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 595529401284 rfl
  have hInt15 : (0 : Int) * 595529401285 ≤ (45773587397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45773587397 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G009082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (555478519414041515481825460738773790435722666013578036731945775657721967597963056483530019052370328855442794137216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (330803790093322392737025574932631229203235978567370145895601405810528090450607108613185269709582745003380406506104227179214208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45773587397 : Int) * (556576292827666204914502180575533671088891224766233521716423778682889516790968691658399781607872398831311737143790902916 : Int) * (330803790093322392737025574932631229203235978567370145895601405810528090450607108613185269709582745003380406506104227179214208984375 : Int) = (25476493582845443290197276475321266253503614632663561000797821283830228845326504387916507272593660431129088460303204050519068149652 : Int) * 595529401285 * 555478519414041515481825460738773790435722666013578036731945775657721967597963056483530019052370328855442794137216796875 := rfl
  have hBridge21 : (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogH0) = N3.frac (25476493582845443290197276475321266253503614632663561000797821283830228845326504387916507272593660431129088460303204050519068149652) (330803790093322392737025574932631229203235978567370145895601405810528090450607108613185269709582745003380406506104227179214208984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (330803790093322392737025574932631229203235978567370145895601405810528090450607108613185269709582745003380406506104227179214208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (330803790093322392737025574932631229203235978567370145895601405810528090450607108613185269709582745003380406506104227179214208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (25476493582845443290197276475321266253503614632663561000797821283830228845326504387916507272593660431129088460303204050519068149652 : Int) * (330803790093322392737025574932631229203235978567370145895601405810528090450607108613185269709582745003380406506104227179214208984375 : Int) = (50952987165690886580394552950642532507007229265327122001595642567660457690653008775833014545187320862258176920606408101038136299304 : Int) * 1 * 330803790093322392737025574932631229203235978567370145895601405810528090450607108613185269709582745003380406506104227179214208984375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogH0)) = N3.frac (50952987165690886580394552950642532507007229265327122001595642567660457690653008775833014545187320862258176920606408101038136299304) (330803790093322392737025574932631229203235978567370145895601405810528090450607108613185269709582745003380406506104227179214208984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1989933162192778775991560334256189698354512423240374091133238437548970847027518962193688791181101595545757159471516859695404669426562744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1185063704677832342216709058072543126866447533090434502132003513876687471398217689474192036017696821202122984002074702465187690249394255293553048095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45773587397 : Int) * (84601761732710603947458272563787481384008582078243863386061939363825493270107801229319517566657441464970239599321694885904597841 : Int) * (1185063704677832342216709058072543126866447533090434502132003513876687471398217689474192036017696821202122984002074702465187690249394255293553048095703125 : Int) = (3872526134612398983497634435209173536465427349956543372980834533125380796455914767181760976175271170057226976303581862778122052679151009877 : Int) * 595529401285 * 1989933162192778775991560334256189698354512423240374091133238437548970847027518962193688791181101595545757159471516859695404669426562744140625 := rfl
  have hBridge31 : (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogP6) = N3.frac (3872526134612398983497634435209173536465427349956543372980834533125380796455914767181760976175271170057226976303581862778122052679151009877) (1185063704677832342216709058072543126866447533090434502132003513876687471398217689474192036017696821202122984002074702465187690249394255293553048095703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (595529401285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (45773587397 : Int) * (45773587397 : Int) * (354655267794870559651225 : Int) = (2095221303190797235609 : Int) * 595529401285 * 595529401285 := rfl
  have hBridge36 : (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogY) = N3.frac (2095221303190797235609) (354655267794870559651225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G009082P05LogY ^ 2) = (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogY) := pow_two q11EdgeS002G009082P05LogY
  have hBridge38 : (q11EdgeS002G009082P05LogY ^ 2) = N3.frac (2095221303190797235609) (354655267794870559651225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 354655267794870559651225 - (2095221303190797235609 : Int) * 1) * (354655267794870559651225 : Int) = (352560046491679762415616 : Int) * 1 * 354655267794870559651225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G009082P05LogY ^ 2)) = N3.frac (352560046491679762415616) (354655267794870559651225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1185063704677832342216709058072543126866447533090434502132003513876687471398217689474192036017696821202122984002074702465187690249394255293553048095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (354655267794870559651225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1178062622372986020156220833081438948681922526385676861256098197962981186524144903282919329843348552982718469812904194230381219802988397828505600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (352560046491679762415616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3872526134612398983497634435209173536465427349956543372980834533125380796455914767181760976175271170057226976303581862778122052679151009877 : Int) * 354655267794870559651225 * (1178062622372986020156220833081438948681922526385676861256098197962981186524144903282919329843348552982718469812904194230381219802988397828505600000000000 : Int) = (3872526134612398983497634435209173536465427349956543372980834533125380796455914767181760976175271170057226976303581862778122052679151009877 : Int) * 1185063704677832342216709058072543126866447533090434502132003513876687471398217689474192036017696821202122984002074702465187690249394255293553048095703125 * (352560046491679762415616 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogP6) / ((1 : Rat) - (q11EdgeS002G009082P05LogY ^ 2))) = N3.frac (3872526134612398983497634435209173536465427349956543372980834533125380796455914767181760976175271170057226976303581862778122052679151009877) (1178062622372986020156220833081438948681922526385676861256098197962981186524144903282919329843348552982718469812904194230381219802988397828505600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1178062622372986020156220833081438948681922526385676861256098197962981186524144903282919329843348552982718469812904194230381219802988397828505600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (589031311186493010078110416540719474340961263192838430628049098981490593262072451641459664921674276491359234906452097115190609901494198914252800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (3872526134612398983497634435209173536465427349956543372980834533125380796455914767181760976175271170057226976303581862778122052679151009877 : Int) * (589031311186493010078110416540719474340961263192838430628049098981490593262072451641459664921674276491359234906452097115190609901494198914252800000000000 : Int) = (3872526134612398983497634435209173536465427349956543372980834533125380796455914767181760976175271170057226976303581862778122052679151009877 : Int) * 1 * 1178062622372986020156220833081438948681922526385676861256098197962981186524144903282919329843348552982718469812904194230381219802988397828505600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogP6) / ((1 : Rat) - (q11EdgeS002G009082P05LogY ^ 2)))) = N3.frac (3872526134612398983497634435209173536465427349956543372980834533125380796455914767181760976175271170057226976303581862778122052679151009877) (589031311186493010078110416540719474340961263192838430628049098981490593262072451641459664921674276491359234906452097115190609901494198914252800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G009082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G009082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G009082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G009082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1282605977365 : Int) * 274877906944 - (320651494341 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS002G009082P05LogUp - q11EdgeS002G009082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1282605977364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (320651494341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1282605977364 : Int) = (1 : Int) * 1099511627776 * (320651494341 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G009082P05LogUp - q11EdgeS002G009082P05LogDown) / q11EdgeS002G009082P05LogDown) = N3.frac (1) (1282605977364) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (330803790093322392737025574932631229203235978567370145895601405810528090450607108613185269709582745003380406506104227179214208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (589031311186493010078110416540719474340961263192838430628049098981490593262072451641459664921674276491359234906452097115190609901494198914252800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (19438033269154269332577643745843742653251721685363668210725620266389189577648390904168168942415251124214854751912919204801290126749308564170342400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((50952987165690886580394552950642532507007229265327122001595642567660457690653008775833014545187320862258176920606408101038136299304 : Int) * 589031311186493010078110416540719474340961263192838430628049098981490593262072451641459664921674276491359234906452097115190609901494198914252800000000000 - (3872526134612398983497634435209173536465427349956543372980834533125380796455914767181760976175271170057226976303581862778122052679151009877 : Int) * 330803790093322392737025574932631229203235978567370145895601405810528090450607108613185269709582745003380406506104227179214208984375) * (19438033269154269332577643745843742653251721685363668210725620266389189577648390904168168942415251124214854751912919204801290126749308564170342400000000000 : Int) = (2993997920670862409730476570783734272745728884168813465200445202948964194379942839033417131381656295306345692583128502570235993676018942950664511653262603 : Int) * 330803790093322392737025574932631229203235978567370145895601405810528090450607108613185269709582745003380406506104227179214208984375 * 589031311186493010078110416540719474340961263192838430628049098981490593262072451641459664921674276491359234906452097115190609901494198914252800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogP6) / ((1 : Rat) - (q11EdgeS002G009082P05LogY ^ 2))))) = N3.frac (2993997920670862409730476570783734272745728884168813465200445202948964194379942839033417131381656295306345692583128502570235993676018942950664511653262603) (19438033269154269332577643745843742653251721685363668210725620266389189577648390904168168942415251124214854751912919204801290126749308564170342400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G009082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (19438033269154269332577643745843742653251721685363668210725620266389189577648390904168168942415251124214854751912919204801290126749308564170342400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (189824543644084661450953552205505299348161344583629572370367385413956929469222567423517274828273936759910690936649601609387598894036216446976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2993997920670862409730476570783734272745728884168813465200445202948964194379942839033417131381656295306345692583128502570235993676018942950664511653262603 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 19438033269154269332577643745843742653251721685363668210725620266389189577648390904168168942415251124214854751912919204801290126749308564170342400000000000) * (189824543644084661450953552205505299348161344583629572370367385413956929469222567423517274828273936759910690936649601609387598894036216446976000000000000000000000 : Int) = (160814608172026960311735154761686562684923310431951593752143384382542616511375554191361654996552575727643939687787226564391455294593014972447413263699853301394867 : Int) * 19438033269154269332577643745843742653251721685363668210725620266389189577648390904168168942415251124214854751912919204801290126749308564170342400000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogP6) / ((1 : Rat) - (q11EdgeS002G009082P05LogY ^ 2))))) + ((q11EdgeS002G009082P05LogK : Rat) * L2.lo)) = N3.frac (160814608172026960311735154761686562684923310431951593752143384382542616511375554191361654996552575727643939687787226564391455294593014972447413263699853301394867) (189824543644084661450953552205505299348161344583629572370367385413956929469222567423517274828273936759910690936649601609387598894036216446976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (330803790093322392737025574932631229203235978567370145895601405810528090450607108613185269709582745003380406506104227179214208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (589031311186493010078110416540719474340961263192838430628049098981490593262072451641459664921674276491359234906452097115190609901494198914252800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3887606653830853866515528749168748530650344337072733642145124053277837915529678180833633788483050224842970950382583840960258025349861712834068480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((50952987165690886580394552950642532507007229265327122001595642567660457690653008775833014545187320862258176920606408101038136299304 : Int) * 589031311186493010078110416540719474340961263192838430628049098981490593262072451641459664921674276491359234906452097115190609901494198914252800000000000 + (3872526134612398983497634435209173536465427349956543372980834533125380796455914767181760976175271170057226976303581862778122052679151009877 : Int) * 330803790093322392737025574932631229203235978567370145895601405810528090450607108613185269709582745003380406506104227179214208984375) * (3887606653830853866515528749168748530650344337072733642145124053277837915529678180833633788483050224842970950382583840960258025349861712834068480000000000 : Int) = (598799584134223599291072197823329023323690537924444036681108466962316185891825822833196644351258058306154652096070455910134406015792459801228267123982897 : Int) * 330803790093322392737025574932631229203235978567370145895601405810528090450607108613185269709582745003380406506104227179214208984375 * 589031311186493010078110416540719474340961263192838430628049098981490593262072451641459664921674276491359234906452097115190609901494198914252800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogP6) / ((1 : Rat) - (q11EdgeS002G009082P05LogY ^ 2))))) = N3.frac (598799584134223599291072197823329023323690537924444036681108466962316185891825822833196644351258058306154652096070455910134406015792459801228267123982897) (3887606653830853866515528749168748530650344337072733642145124053277837915529678180833633788483050224842970950382583840960258025349861712834068480000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3887606653830853866515528749168748530650344337072733642145124053277837915529678180833633788483050224842970950382583840960258025349861712834068480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1282605977364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3887606653830853866515528749168748530650344337072733642145124053277837915529678180833633788483050224842970950382583840960258025349861712834068480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((598799584134223599291072197823329023323690537924444036681108466962316185891825822833196644351258058306154652096070455910134406015792459801228267123982897 : Int) * 1282605977364 + (1 : Int) * 3887606653830853866515528749168748530650344337072733642145124053277837915529678180833633788483050224842970950382583840960258025349861712834068480000000000) * (3887606653830853866515528749168748530650344337072733642145124053277837915529678180833633788483050224842970950382583840960258025349861712834068480000000000 : Int) = (598799584137254621072072023881547674572013201460777217833785611942259346784002553544609310878914059688110059685607365254968333013343562432836587123982897 : Int) * 3887606653830853866515528749168748530650344337072733642145124053277837915529678180833633788483050224842970950382583840960258025349861712834068480000000000 * 1282605977364 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogP6) / ((1 : Rat) - (q11EdgeS002G009082P05LogY ^ 2))))) + ((q11EdgeS002G009082P05LogUp - q11EdgeS002G009082P05LogDown) / q11EdgeS002G009082P05LogDown)) = N3.frac (598799584137254621072072023881547674572013201460777217833785611942259346784002553544609310878914059688110059685607365254968333013343562432836587123982897) (3887606653830853866515528749168748530650344337072733642145124053277837915529678180833633788483050224842970950382583840960258025349861712834068480000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G009082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3887606653830853866515528749168748530650344337072733642145124053277837915529678180833633788483050224842970950382583840960258025349861712834068480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (189824543644084661450953552205505299348161344583629572370367385413956929469222567423517274828273936759910690936649601609387598894036216446976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((598799584137254621072072023881547674572013201460777217833785611942259346784002553544609310878914059688110059685607365254968333013343562432836587123982897 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3887606653830853866515528749168748530650344337072733642145124053277837915529678180833633788483050224842970950382583840960258025349861712834068480000000000) * (189824543644084661450953552205505299348161344583629572370367385413956929469222567423517274828273936759910690936649601609387598894036216446976000000000000000000000 : Int) = (160814608172177455386435560834861937386553337452273042644933761125195899790191916974135274260132286606924923816569683349829155745204458218720066721643224302998093 : Int) * 3887606653830853866515528749168748530650344337072733642145124053277837915529678180833633788483050224842970950382583840960258025349861712834068480000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogP6) / ((1 : Rat) - (q11EdgeS002G009082P05LogY ^ 2))))) + ((q11EdgeS002G009082P05LogUp - q11EdgeS002G009082P05LogDown) / q11EdgeS002G009082P05LogDown)) + ((q11EdgeS002G009082P05LogK : Rat) * L2.hi)) = N3.frac (160814608172177455386435560834861937386553337452273042644933761125195899790191916974135274260132286606924923816569683349829155745204458218720066721643224302998093) (189824543644084661450953552205505299348161344583629572370367385413956929469222567423517274828273936759910690936649601609387598894036216446976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (189824543644084661450953552205505299348161344583629572370367385413956929469222567423517274828273936759910690936649601609387598894036216446976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (931478765637 : Int) * 189824543644084661450953552205505299348161344583629572370367385413956929469222567423517274828273936759910690936649601609387598894036216446976000000000000000000000 ≤ (160814608172026960311735154761686562684923310431951593752143384382542616511375554191361654996552575727643939687787226564391455294593014972447413263699853301394867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186180656654016182020754704118780108484168738056671689803450024238563324116274121182148446247086147430328435854387840511378246992232806767486435709077746501025792 rfl
  have hInt114 : (160814608172026960311735154761686562684923310431951593752143384382542616511375554191361654996552575727643939687787226564391455294593014972447413263699853301394867 : Int) * 1099511627776 < ((931478765637 : Int)+1) * 189824543644084661450953552205505299348161344583629572370367385413956929469222567423517274828273936759910690936649601609387598894036216446976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3643886990068479430198848086725190863992606526957882566917361175393605352948446241368828581187789329582255082261761098009351901803409679489564290922253498974207 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogP6) / ((1 : Rat) - (q11EdgeS002G009082P05LogY ^ 2))))) + ((q11EdgeS002G009082P05LogK : Rat) * L2.lo))) = N3.frac (931478765637) 1099511627776 := root129_rdn_cert (931478765637 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (189824543644084661450953552205505299348161344583629572370367385413956929469222567423517274828273936759910690936649601609387598894036216446976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((931478765639 : Int)-1) * 189824543644084661450953552205505299348161344583629572370367385413956929469222567423517274828273936759910690936649601609387598894036216446976000000000000000000000 < (160814608172177455386435560834861937386553337452273042644933761125195899790191916974135274260132286606924923816569683349829155745204458218720066721643224302998093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161827197566045717615053559221236138768506696351782160496086785906827896518218762368029473024503302591238018066720633992067306300083438578581442910516271453831167 rfl
  have hInt118 : (160814608172177455386435560834861937386553337452273042644933761125195899790191916974135274260132286606924923816569683349829155745204458218720066721643224302998093 : Int) * 1099511627776 ≤ (931478765639 : Int) * 189824543644084661450953552205505299348161344583629572370367385413956929469222567423517274828273936759910690936649601609387598894036216446976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27997346078038943835899992984269160579654648231847411874280599507129032951003805055487801803770634168672672869928967617320292593952777868394557089483728546168832 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogP6) / ((1 : Rat) - (q11EdgeS002G009082P05LogY ^ 2))))) + ((q11EdgeS002G009082P05LogUp - q11EdgeS002G009082P05LogDown) / q11EdgeS002G009082P05LogDown)) + ((q11EdgeS002G009082P05LogK : Rat) * L2.hi))) = N3.frac (931478765639) 1099511627776 := root129_rup_cert (931478765639 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G009082P05LogPositive.lo = N3.frac (931478765637) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G009082P05LogPositive.hi = N3.frac (931478765639) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (931478765637 : Int) * 1099511627776 = (931478765637 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogP6) / ((1 : Rat) - (q11EdgeS002G009082P05LogY ^ 2))))) + ((q11EdgeS002G009082P05LogK : Rat) * L2.lo))) = q11EdgeS002G009082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (931478765639 : Int) * 1099511627776 = (931478765639 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G009082P05LogY * q11EdgeS002G009082P05LogP6) / ((1 : Rat) - (q11EdgeS002G009082P05LogY ^ 2))))) + ((q11EdgeS002G009082P05LogUp - q11EdgeS002G009082P05LogDown) / q11EdgeS002G009082P05LogDown)) + ((q11EdgeS002G009082P05LogK : Rat) * L2.hi))) = q11EdgeS002G009082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G009082P05LogValue : QI := ⟨((931478765637 : Rat) / 1099511627776), ((931478765639 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G009082P05LogValue_exact : logI q11EdgeS002G009082P05LogArgument = q11EdgeS002G009082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G009082P05LogArgument q11EdgeS002G009082P05LogK q11EdgeS002G009082P05LogPositive q11EdgeS002G009082P05LogValue q11EdgeS002G009082P05LogK_exact q11EdgeS002G009082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P05LogArgument = N3.frac (57498919662469820661135131357436556279049) (24645421847852539427617352659752006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24645421847852539427617352659752006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24645421847852539427617352659752006249999 rfl
  have hInt7 : (0 : Int) * 24645421847852539427617352659752006250000 < (57498919662469820661135131357436556279049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57498919662469820661135131357436556279048 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G009082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G009082P05LogPositive.lo = N3.frac (931478765637) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G009082P05LogPositive.hi = N3.frac (931478765639) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G009082P05LogValue.lo = N3.frac (931478765637) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G009082P05LogValue.hi = N3.frac (931478765639) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (931478765637 : Int) * 1099511627776 = (931478765637 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G009082P05LogPositive.lo = q11EdgeS002G009082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (931478765639 : Int) * 1099511627776 = (931478765639 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G009082P05LogPositive.hi = q11EdgeS002G009082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G009082P05AtanMagnitude : Rat := ((238524032976810426493 : Rat) / 24600921831250000000)
def q11EdgeS002G009082P05AtanReduced : Rat := ((24600921831250000000 : Rat) / 238524032976810426493)
def q11EdgeS002G009082P05AtanRatio : Rat := ((24600921831250000000 : Rat) / 238524032976810426493)
def q11EdgeS002G009082P05AtanDown : Rat := ((113401569099 : Rat) / 1099511627776)
def q11EdgeS002G009082P05AtanUp : Rat := ((28350392275 : Rat) / 274877906944)
def q11EdgeS002G009082P05AtanIndex : Nat := 0
theorem q11EdgeS002G009082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G009082P05AtanArgument = q11EdgeS002G009082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G009082P05AtanArgument = N3.frac (238524032976810426493) (24600921831250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24600921831250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24600921831249999999 rfl
  have hInt5 : (0 : Int) * 24600921831250000000 ≤ (238524032976810426493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 238524032976810426493 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G009082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G009082P05AtanMagnitude = N3.frac (238524032976810426493) (24600921831250000000) := rfl
  have hInt8 : (24600921831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24600921831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (238524032976810426493 : Int) * 24600921831250000000 = (238524032976810426493 : Int) * 24600921831250000000 := rfl
  have hBridge11 : q11EdgeS002G009082P05AtanArgument = q11EdgeS002G009082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G009082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G009082P05AtanMagnitude = q11EdgeS002G009082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G009082P05AtanMagnitude = N3.frac (238524032976810426493) (24600921831250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24600921831250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24600921831249999999 rfl
  have hInt5 : (1 : Int) * 24600921831250000000 < (238524032976810426493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213923111145560426492 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G009082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (24600921831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (238524032976810426493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (238524032976810426493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 24600921831250000000 * (238524032976810426493 : Int) = (24600921831250000000 : Int) * 1 * (238524032976810426493 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G009082P05AtanMagnitude) = N3.frac (24600921831250000000) (238524032976810426493) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G009082P05AtanReduced = N3.frac (24600921831250000000) (238524032976810426493) := rfl
  have hInt14 : (238524032976810426493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (238524032976810426493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (24600921831250000000 : Int) * 238524032976810426493 = (24600921831250000000 : Int) * 238524032976810426493 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G009082P05AtanMagnitude) = q11EdgeS002G009082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G009082P05AtanIndex_exact : atIdx q11EdgeS002G009082P05AtanReduced = q11EdgeS002G009082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G009082P05AtanReduced = N3.frac (24600921831250000000) (238524032976810426493) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (238524032976810426493 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 238524032976810426492 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (24600921831250000000 : Int) * 8 < (1 : Int) * 238524032976810426493 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41716658326810426492 rfl
  have hBridge13 : q11EdgeS002G009082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G009082P05AtanIndex]
theorem q11EdgeS002G009082P05AtanRatio_exact : (q11EdgeS002G009082P05AtanReduced - (q11EdgeS002G009082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G009082P05AtanReduced * ((q11EdgeS002G009082P05AtanIndex : Rat) / 4)) = q11EdgeS002G009082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G009082P05AtanReduced = N3.frac (24600921831250000000) (238524032976810426493) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G009082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G009082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G009082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G009082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (238524032976810426493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (238524032976810426493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((24600921831250000000 : Int) * 1 - (0 : Int) * 238524032976810426493) * (238524032976810426493 : Int) = (24600921831250000000 : Int) * 238524032976810426493 * 1 := rfl
  have hBridge16 : (q11EdgeS002G009082P05AtanReduced - ((q11EdgeS002G009082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (24600921831250000000) (238524032976810426493) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (238524032976810426493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24600921831250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 238524032976810426493 * 1 := rfl
  have hBridge22 : (q11EdgeS002G009082P05AtanReduced * ((q11EdgeS002G009082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G009082P05AtanReduced * ((q11EdgeS002G009082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (238524032976810426493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (238524032976810426493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (24600921831250000000 : Int) * 1 * (238524032976810426493 : Int) = (24600921831250000000 : Int) * 238524032976810426493 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G009082P05AtanReduced - ((q11EdgeS002G009082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G009082P05AtanReduced * ((q11EdgeS002G009082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (24600921831250000000) (238524032976810426493) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G009082P05AtanRatio = N3.frac (24600921831250000000) (238524032976810426493) := rfl
  have hInt35 : (238524032976810426493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (238524032976810426493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (24600921831250000000 : Int) * 238524032976810426493 = (24600921831250000000 : Int) * 238524032976810426493 := rfl
  have hBridge38 : ((q11EdgeS002G009082P05AtanReduced - ((q11EdgeS002G009082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G009082P05AtanReduced * ((q11EdgeS002G009082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G009082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G009082P05AtanDown_exact : rdn q11EdgeS002G009082P05AtanRatio = q11EdgeS002G009082P05AtanDown := by
  have hBridge1 : q11EdgeS002G009082P05AtanRatio = N3.frac (24600921831250000000) (238524032976810426493) := rfl
  have hInt2 : 0 < (238524032976810426493 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (113401569099 : Int) * 238524032976810426493 ≤ (24600921831250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75900040230400260193 rfl
  have hInt4 : (24600921831250000000 : Int) * 1099511627776 < ((113401569099 : Int)+1) * 238524032976810426493 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162623992746410166299 rfl
  have hBridge5 : (rdn q11EdgeS002G009082P05AtanRatio) = N3.frac (113401569099) 1099511627776 := root129_rdn_cert (113401569099 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G009082P05AtanDown = N3.frac (113401569099) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (113401569099 : Int) * 1099511627776 = (113401569099 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G009082P05AtanRatio) = q11EdgeS002G009082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G009082P05AtanUp_exact : rup q11EdgeS002G009082P05AtanRatio = q11EdgeS002G009082P05AtanUp := by
  have hBridge1 : q11EdgeS002G009082P05AtanRatio = N3.frac (24600921831250000000) (238524032976810426493) := rfl
  have hInt2 : 0 < (238524032976810426493 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((113401569100 : Int)-1) * 238524032976810426493 < (24600921831250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75900040230400260192 rfl
  have hInt4 : (24600921831250000000 : Int) * 1099511627776 ≤ (113401569100 : Int) * 238524032976810426493 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162623992746410166300 rfl
  have hBridge5 : (rup q11EdgeS002G009082P05AtanRatio) = N3.frac (113401569100) 1099511627776 := root129_rup_cert (113401569100 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G009082P05AtanUp = N3.frac (28350392275) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (113401569100 : Int) * 274877906944 = (28350392275 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G009082P05AtanRatio) = q11EdgeS002G009082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G009082P05AtanH0 : Rat := ((141523341987104240617556630563806577897713892994668447776733791186204190236508057710897755387463294847429711748437841086531 : Rat) / (55 * 2 ^ 400))
def q11EdgeS002G009082P05AtanH1 : Rat := ((116735127797286178982485863545943995548565802886754981012468028533319138101581465611209599109532847 : Rat) / (165 * 2 ^ 320))
def q11EdgeS002G009082P05AtanH2 : Rat := ((19288855532399863384655481737704018188612642516502444047227548541402629811 : Rat) / (55 * 2 ^ 240))
def q11EdgeS002G009082P05AtanH3 : Rat := ((15944665131133031925083825254577350570418919145815 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G009082P05AtanH4 : Rat := ((13182444772893883476721727 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G009082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G009082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G009082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G009082P05AtanP1 : Rat := ((12859915874115271671801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G009082P05AtanP2 : Rat := ((165377436289321951880045683696467797458583601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G009082P05AtanP3 : Rat := ((2126739918157538359238097138931330567239402000507593464744792735401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G009082P05AtanP4 : Rat := ((27349696433628741244581861304857163327398059581618016764808233606099595867892913106127201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G009082P05AtanP5 : Rat := ((351714795319056082184991027127025180562428162068707014633532043318041946637445731512190326436071980195830759001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G009082P05AtanP6 : Rat := ((4523022679484732958440588838085136902559602503923264999830532648756606270147523531821901203344305471066563549603174256834103998630801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G009082P05AtanH6_exact : hsum (-q11EdgeS002G009082P05AtanDown ^ 2) 6 0 = q11EdgeS002G009082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G009082P05AtanDown = N3.frac (113401569099) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113401569099 : Int) * (113401569099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12859915874115271671801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanDown) = N3.frac (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P05AtanDown ^ 2) = (q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanDown) := pow_two q11EdgeS002G009082P05AtanDown
  have hBridge8 : (q11EdgeS002G009082P05AtanDown ^ 2) = N3.frac (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P05AtanDown ^ 2)) = N3.frac (-12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G009082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G009082P05AtanH5_exact : hsum (-q11EdgeS002G009082P05AtanDown ^ 2) 5 1 = q11EdgeS002G009082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G009082P05AtanDown = N3.frac (113401569099) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113401569099 : Int) * (113401569099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12859915874115271671801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanDown) = N3.frac (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P05AtanDown ^ 2) = (q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanDown) := pow_two q11EdgeS002G009082P05AtanDown
  have hBridge8 : (q11EdgeS002G009082P05AtanDown ^ 2) = N3.frac (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P05AtanDown ^ 2)) = N3.frac (-12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12859915874115271671801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P05AtanDown ^ 2)) * q11EdgeS002G009082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G009082P05AtanDown ^ 2)) * q11EdgeS002G009082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G009082P05AtanDown ^ 2)) * q11EdgeS002G009082P05AtanH6)) = q11EdgeS002G009082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P05AtanDown ^ 2) 5 0 q11EdgeS002G009082P05AtanH6 q11EdgeS002G009082P05AtanH5 q11EdgeS002G009082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_441de3c6f0d5e68a : q11EdgeS002G009082P05AtanH4 = N3.frac (13182444772893883476721727) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G009082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P05AtanH4_exact : hsum (-q11EdgeS002G009082P05AtanDown ^ 2) 4 2 = q11EdgeS002G009082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G009082P05AtanDown = N3.frac (113401569099) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113401569099 : Int) * (113401569099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12859915874115271671801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanDown) = N3.frac (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P05AtanDown ^ 2) = (q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanDown) := pow_two q11EdgeS002G009082P05AtanDown
  have hBridge8 : (q11EdgeS002G009082P05AtanDown ^ 2) = N3.frac (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P05AtanDown ^ 2)) = N3.frac (-12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P05AtanH4 = N3.frac (13182444772893883476721727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_441de3c6f0d5e68a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12859915874115271671801 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12859915874115271671801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P05AtanDown ^ 2)) * q11EdgeS002G009082P05AtanH5) = N3.frac (-12859915874115271671801) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12859915874115271671801 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13182444772893883476721727 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G009082P05AtanDown ^ 2)) * q11EdgeS002G009082P05AtanH5)) = N3.frac (13182444772893883476721727) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13182444772893883476721727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13182444772893883476721727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G009082P05AtanDown ^ 2)) * q11EdgeS002G009082P05AtanH5)) = q11EdgeS002G009082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P05AtanDown ^ 2) 4 1 q11EdgeS002G009082P05AtanH5 q11EdgeS002G009082P05AtanH4 q11EdgeS002G009082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2a3a879b18de0d22 : q11EdgeS002G009082P05AtanH3 = N3.frac (15944665131133031925083825254577350570418919145815) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G009082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P05AtanH3_exact : hsum (-q11EdgeS002G009082P05AtanDown ^ 2) 3 3 = q11EdgeS002G009082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G009082P05AtanDown = N3.frac (113401569099) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113401569099 : Int) * (113401569099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12859915874115271671801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanDown) = N3.frac (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P05AtanDown ^ 2) = (q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanDown) := pow_two q11EdgeS002G009082P05AtanDown
  have hBridge8 : (q11EdgeS002G009082P05AtanDown ^ 2) = N3.frac (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P05AtanDown ^ 2)) = N3.frac (-12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P05AtanH3 = N3.frac (15944665131133031925083825254577350570418919145815) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2a3a879b18de0d22
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P05AtanH4 = N3.frac (13182444772893883476721727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_441de3c6f0d5e68a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12859915874115271671801 : Int) * (13182444772893883476721727 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-18836125643842882165243986471680377970905546703 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P05AtanDown ^ 2)) * q11EdgeS002G009082P05AtanH4) = N3.frac (-18836125643842882165243986471680377970905546703) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-18836125643842882165243986471680377970905546703 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15944665131133031925083825254577350570418919145815 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G009082P05AtanDown ^ 2)) * q11EdgeS002G009082P05AtanH4)) = N3.frac (15944665131133031925083825254577350570418919145815) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15944665131133031925083825254577350570418919145815 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15944665131133031925083825254577350570418919145815 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G009082P05AtanDown ^ 2)) * q11EdgeS002G009082P05AtanH4)) = q11EdgeS002G009082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P05AtanDown ^ 2) 3 2 q11EdgeS002G009082P05AtanH4 q11EdgeS002G009082P05AtanH3 q11EdgeS002G009082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f7b4e147d15638cc : q11EdgeS002G009082P05AtanH2 = N3.frac (19288855532399863384655481737704018188612642516502444047227548541402629811) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G009082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P05AtanH2_exact : hsum (-q11EdgeS002G009082P05AtanDown ^ 2) 2 4 = q11EdgeS002G009082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G009082P05AtanDown = N3.frac (113401569099) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113401569099 : Int) * (113401569099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12859915874115271671801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanDown) = N3.frac (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P05AtanDown ^ 2) = (q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanDown) := pow_two q11EdgeS002G009082P05AtanDown
  have hBridge8 : (q11EdgeS002G009082P05AtanDown ^ 2) = N3.frac (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P05AtanDown ^ 2)) = N3.frac (-12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P05AtanH2 = N3.frac (19288855532399863384655481737704018188612642516502444047227548541402629811) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f7b4e147d15638cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P05AtanH3 = N3.frac (15944665131133031925083825254577350570418919145815) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2a3a879b18de0d22
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12859915874115271671801 : Int) * (15944665131133031925083825254577350570418919145815 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-29292436032472848152158154093617097097936069825872898422023934563237545 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P05AtanDown ^ 2)) * q11EdgeS002G009082P05AtanH3) = N3.frac (-29292436032472848152158154093617097097936069825872898422023934563237545) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-29292436032472848152158154093617097097936069825872898422023934563237545 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19288855532399863384655481737704018188612642516502444047227548541402629811 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G009082P05AtanDown ^ 2)) * q11EdgeS002G009082P05AtanH3)) = N3.frac (19288855532399863384655481737704018188612642516502444047227548541402629811) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19288855532399863384655481737704018188612642516502444047227548541402629811 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19288855532399863384655481737704018188612642516502444047227548541402629811 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G009082P05AtanDown ^ 2)) * q11EdgeS002G009082P05AtanH3)) = q11EdgeS002G009082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P05AtanDown ^ 2) 2 3 q11EdgeS002G009082P05AtanH3 q11EdgeS002G009082P05AtanH2 q11EdgeS002G009082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e823bfeba550f180 : q11EdgeS002G009082P05AtanH1 = N3.frac (116735127797286178982485863545943995548565802886754981012468028533319138101581465611209599109532847) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G009082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P05AtanH1_exact : hsum (-q11EdgeS002G009082P05AtanDown ^ 2) 1 5 = q11EdgeS002G009082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G009082P05AtanDown = N3.frac (113401569099) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113401569099 : Int) * (113401569099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12859915874115271671801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanDown) = N3.frac (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P05AtanDown ^ 2) = (q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanDown) := pow_two q11EdgeS002G009082P05AtanDown
  have hBridge8 : (q11EdgeS002G009082P05AtanDown ^ 2) = N3.frac (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P05AtanDown ^ 2)) = N3.frac (-12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P05AtanH1 = N3.frac (116735127797286178982485863545943995548565802886754981012468028533319138101581465611209599109532847) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e823bfeba550f180
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P05AtanH2 = N3.frac (19288855532399863384655481737704018188612642516502444047227548541402629811) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f7b4e147d15638cc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-12859915874115271671801 : Int) * (19288855532399863384655481737704018188612642516502444047227548541402629811 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-248053059454625183080110097793790251527648614286973778206419965634315605451254880017771890659611 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P05AtanDown ^ 2)) * q11EdgeS002G009082P05AtanH2) = N3.frac (-248053059454625183080110097793790251527648614286973778206419965634315605451254880017771890659611) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-248053059454625183080110097793790251527648614286973778206419965634315605451254880017771890659611 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (116735127797286178982485863545943995548565802886754981012468028533319138101581465611209599109532847 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G009082P05AtanDown ^ 2)) * q11EdgeS002G009082P05AtanH2)) = N3.frac (116735127797286178982485863545943995548565802886754981012468028533319138101581465611209599109532847) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (116735127797286178982485863545943995548565802886754981012468028533319138101581465611209599109532847 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (116735127797286178982485863545943995548565802886754981012468028533319138101581465611209599109532847 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G009082P05AtanDown ^ 2)) * q11EdgeS002G009082P05AtanH2)) = q11EdgeS002G009082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P05AtanDown ^ 2) 1 4 q11EdgeS002G009082P05AtanH2 q11EdgeS002G009082P05AtanH1 q11EdgeS002G009082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2b1a82ffa046d041 : q11EdgeS002G009082P05AtanH0 = N3.frac (141523341987104240617556630563806577897713892994668447776733791186204190236508057710897755387463294847429711748437841086531) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G009082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P05AtanH0_exact : hsum (-q11EdgeS002G009082P05AtanDown ^ 2) 0 6 = q11EdgeS002G009082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G009082P05AtanDown = N3.frac (113401569099) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113401569099 : Int) * (113401569099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12859915874115271671801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanDown) = N3.frac (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P05AtanDown ^ 2) = (q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanDown) := pow_two q11EdgeS002G009082P05AtanDown
  have hBridge8 : (q11EdgeS002G009082P05AtanDown ^ 2) = N3.frac (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P05AtanDown ^ 2)) = N3.frac (-12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P05AtanH0 = N3.frac (141523341987104240617556630563806577897713892994668447776733791186204190236508057710897755387463294847429711748437841086531) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2b1a82ffa046d041
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P05AtanH1 = N3.frac (116735127797286178982485863545943995548565802886754981012468028533319138101581465611209599109532847) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e823bfeba550f180
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-12859915874115271671801 : Int) * (116735127797286178982485863545943995548565802886754981012468028533319138101581465611209599109532847 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-500401307675731813518923896359075190419925610938845428952473423531428974418207993732739042944285881544962710063271049149 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P05AtanDown ^ 2)) * q11EdgeS002G009082P05AtanH1) = N3.frac (-500401307675731813518923896359075190419925610938845428952473423531428974418207993732739042944285881544962710063271049149) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-500401307675731813518923896359075190419925610938845428952473423531428974418207993732739042944285881544962710063271049149 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141523341987104240617556630563806577897713892994668447776733791186204190236508057710897755387463294847429711748437841086531 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G009082P05AtanDown ^ 2)) * q11EdgeS002G009082P05AtanH1)) = N3.frac (141523341987104240617556630563806577897713892994668447776733791186204190236508057710897755387463294847429711748437841086531) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141523341987104240617556630563806577897713892994668447776733791186204190236508057710897755387463294847429711748437841086531 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141523341987104240617556630563806577897713892994668447776733791186204190236508057710897755387463294847429711748437841086531 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G009082P05AtanDown ^ 2)) * q11EdgeS002G009082P05AtanH1)) = q11EdgeS002G009082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P05AtanDown ^ 2) 0 5 q11EdgeS002G009082P05AtanH1 q11EdgeS002G009082P05AtanH0 q11EdgeS002G009082P05AtanH1_exact hBridge33
theorem q11EdgeS002G009082P05AtanP0_exact : (q11EdgeS002G009082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G009082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G009082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G009082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2475bcc752ff8e5b : q11EdgeS002G009082P05AtanP1 = N3.frac (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G009082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P05AtanP1_exact : (q11EdgeS002G009082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G009082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G009082P05AtanP1 = N3.frac (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2475bcc752ff8e5b
  have hBridge2 : q11EdgeS002G009082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G009082P05AtanDown = N3.frac (113401569099) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113401569099 : Int) * (113401569099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12859915874115271671801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanDown) = N3.frac (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P05AtanDown ^ 2) = (q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanDown) := pow_two q11EdgeS002G009082P05AtanDown
  have hBridge10 : (q11EdgeS002G009082P05AtanDown ^ 2) = N3.frac (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12859915874115271671801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12859915874115271671801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P05AtanP0 * (q11EdgeS002G009082P05AtanDown ^ 2)) = N3.frac (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12859915874115271671801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12859915874115271671801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P05AtanP0 * (q11EdgeS002G009082P05AtanDown ^ 2)) = q11EdgeS002G009082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P05AtanDown ^ 2) 0 q11EdgeS002G009082P05AtanP0 q11EdgeS002G009082P05AtanP1 q11EdgeS002G009082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a50e4f8bd914da9c : q11EdgeS002G009082P05AtanP2 = N3.frac (165377436289321951880045683696467797458583601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G009082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P05AtanP2_exact : (q11EdgeS002G009082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G009082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G009082P05AtanP2 = N3.frac (165377436289321951880045683696467797458583601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a50e4f8bd914da9c
  have hBridge2 : q11EdgeS002G009082P05AtanP1 = N3.frac (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2475bcc752ff8e5b
  have hBridge3 : q11EdgeS002G009082P05AtanDown = N3.frac (113401569099) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113401569099 : Int) * (113401569099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12859915874115271671801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanDown) = N3.frac (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P05AtanDown ^ 2) = (q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanDown) := pow_two q11EdgeS002G009082P05AtanDown
  have hBridge10 : (q11EdgeS002G009082P05AtanDown ^ 2) = N3.frac (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12859915874115271671801 : Int) * (12859915874115271671801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (165377436289321951880045683696467797458583601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P05AtanP1 * (q11EdgeS002G009082P05AtanDown ^ 2)) = N3.frac (165377436289321951880045683696467797458583601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (165377436289321951880045683696467797458583601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (165377436289321951880045683696467797458583601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P05AtanP1 * (q11EdgeS002G009082P05AtanDown ^ 2)) = q11EdgeS002G009082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P05AtanDown ^ 2) 1 q11EdgeS002G009082P05AtanP1 q11EdgeS002G009082P05AtanP2 q11EdgeS002G009082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_16d32d5d4e318b36 : q11EdgeS002G009082P05AtanP3 = N3.frac (2126739918157538359238097138931330567239402000507593464744792735401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G009082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P05AtanP3_exact : (q11EdgeS002G009082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G009082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G009082P05AtanP3 = N3.frac (2126739918157538359238097138931330567239402000507593464744792735401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_16d32d5d4e318b36
  have hBridge2 : q11EdgeS002G009082P05AtanP2 = N3.frac (165377436289321951880045683696467797458583601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a50e4f8bd914da9c
  have hBridge3 : q11EdgeS002G009082P05AtanDown = N3.frac (113401569099) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113401569099 : Int) * (113401569099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12859915874115271671801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanDown) = N3.frac (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P05AtanDown ^ 2) = (q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanDown) := pow_two q11EdgeS002G009082P05AtanDown
  have hBridge10 : (q11EdgeS002G009082P05AtanDown ^ 2) = N3.frac (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (165377436289321951880045683696467797458583601 : Int) * (12859915874115271671801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2126739918157538359238097138931330567239402000507593464744792735401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P05AtanP2 * (q11EdgeS002G009082P05AtanDown ^ 2)) = N3.frac (2126739918157538359238097138931330567239402000507593464744792735401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2126739918157538359238097138931330567239402000507593464744792735401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2126739918157538359238097138931330567239402000507593464744792735401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P05AtanP2 * (q11EdgeS002G009082P05AtanDown ^ 2)) = q11EdgeS002G009082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P05AtanDown ^ 2) 2 q11EdgeS002G009082P05AtanP2 q11EdgeS002G009082P05AtanP3 q11EdgeS002G009082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_28b770aae10c652a : q11EdgeS002G009082P05AtanP4 = N3.frac (27349696433628741244581861304857163327398059581618016764808233606099595867892913106127201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G009082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P05AtanP4_exact : (q11EdgeS002G009082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G009082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G009082P05AtanP4 = N3.frac (27349696433628741244581861304857163327398059581618016764808233606099595867892913106127201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_28b770aae10c652a
  have hBridge2 : q11EdgeS002G009082P05AtanP3 = N3.frac (2126739918157538359238097138931330567239402000507593464744792735401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_16d32d5d4e318b36
  have hBridge3 : q11EdgeS002G009082P05AtanDown = N3.frac (113401569099) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113401569099 : Int) * (113401569099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12859915874115271671801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanDown) = N3.frac (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P05AtanDown ^ 2) = (q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanDown) := pow_two q11EdgeS002G009082P05AtanDown
  have hBridge10 : (q11EdgeS002G009082P05AtanDown ^ 2) = N3.frac (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2126739918157538359238097138931330567239402000507593464744792735401 : Int) * (12859915874115271671801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (27349696433628741244581861304857163327398059581618016764808233606099595867892913106127201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P05AtanP3 * (q11EdgeS002G009082P05AtanDown ^ 2)) = N3.frac (27349696433628741244581861304857163327398059581618016764808233606099595867892913106127201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27349696433628741244581861304857163327398059581618016764808233606099595867892913106127201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (27349696433628741244581861304857163327398059581618016764808233606099595867892913106127201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P05AtanP3 * (q11EdgeS002G009082P05AtanDown ^ 2)) = q11EdgeS002G009082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P05AtanDown ^ 2) 3 q11EdgeS002G009082P05AtanP3 q11EdgeS002G009082P05AtanP4 q11EdgeS002G009082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_18662a66e3a29ed1 : q11EdgeS002G009082P05AtanP5 = N3.frac (351714795319056082184991027127025180562428162068707014633532043318041946637445731512190326436071980195830759001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G009082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P05AtanP5_exact : (q11EdgeS002G009082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G009082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G009082P05AtanP5 = N3.frac (351714795319056082184991027127025180562428162068707014633532043318041946637445731512190326436071980195830759001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_18662a66e3a29ed1
  have hBridge2 : q11EdgeS002G009082P05AtanP4 = N3.frac (27349696433628741244581861304857163327398059581618016764808233606099595867892913106127201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_28b770aae10c652a
  have hBridge3 : q11EdgeS002G009082P05AtanDown = N3.frac (113401569099) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113401569099 : Int) * (113401569099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12859915874115271671801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanDown) = N3.frac (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P05AtanDown ^ 2) = (q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanDown) := pow_two q11EdgeS002G009082P05AtanDown
  have hBridge10 : (q11EdgeS002G009082P05AtanDown ^ 2) = N3.frac (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27349696433628741244581861304857163327398059581618016764808233606099595867892913106127201 : Int) * (12859915874115271671801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (351714795319056082184991027127025180562428162068707014633532043318041946637445731512190326436071980195830759001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P05AtanP4 * (q11EdgeS002G009082P05AtanDown ^ 2)) = N3.frac (351714795319056082184991027127025180562428162068707014633532043318041946637445731512190326436071980195830759001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (351714795319056082184991027127025180562428162068707014633532043318041946637445731512190326436071980195830759001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (351714795319056082184991027127025180562428162068707014633532043318041946637445731512190326436071980195830759001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P05AtanP4 * (q11EdgeS002G009082P05AtanDown ^ 2)) = q11EdgeS002G009082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P05AtanDown ^ 2) 4 q11EdgeS002G009082P05AtanP4 q11EdgeS002G009082P05AtanP5 q11EdgeS002G009082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5755c9ea95227736 : q11EdgeS002G009082P05AtanP6 = N3.frac (4523022679484732958440588838085136902559602503923264999830532648756606270147523531821901203344305471066563549603174256834103998630801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G009082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P05AtanP6_exact : (q11EdgeS002G009082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G009082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G009082P05AtanP6 = N3.frac (4523022679484732958440588838085136902559602503923264999830532648756606270147523531821901203344305471066563549603174256834103998630801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5755c9ea95227736
  have hBridge2 : q11EdgeS002G009082P05AtanP5 = N3.frac (351714795319056082184991027127025180562428162068707014633532043318041946637445731512190326436071980195830759001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_18662a66e3a29ed1
  have hBridge3 : q11EdgeS002G009082P05AtanDown = N3.frac (113401569099) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113401569099 : Int) * (113401569099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12859915874115271671801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanDown) = N3.frac (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P05AtanDown ^ 2) = (q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanDown) := pow_two q11EdgeS002G009082P05AtanDown
  have hBridge10 : (q11EdgeS002G009082P05AtanDown ^ 2) = N3.frac (12859915874115271671801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (351714795319056082184991027127025180562428162068707014633532043318041946637445731512190326436071980195830759001 : Int) * (12859915874115271671801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4523022679484732958440588838085136902559602503923264999830532648756606270147523531821901203344305471066563549603174256834103998630801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P05AtanP5 * (q11EdgeS002G009082P05AtanDown ^ 2)) = N3.frac (4523022679484732958440588838085136902559602503923264999830532648756606270147523531821901203344305471066563549603174256834103998630801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4523022679484732958440588838085136902559602503923264999830532648756606270147523531821901203344305471066563549603174256834103998630801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4523022679484732958440588838085136902559602503923264999830532648756606270147523531821901203344305471066563549603174256834103998630801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P05AtanP5 * (q11EdgeS002G009082P05AtanDown ^ 2)) = q11EdgeS002G009082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P05AtanDown ^ 2) 5 q11EdgeS002G009082P05AtanP5 q11EdgeS002G009082P05AtanP6 q11EdgeS002G009082P05AtanP5_exact hBridge19
def q11EdgeS002G009082P05AtanSeries : QI := ⟨((19402013057264891899781356096680860970773745735410372021074220968358257911896384055600541387001231130306755223154543170523378013127504975048606955905067662879 : Rat) / (55 * 2 ^ 520)), ((19402013057440928144324245863881713275669671388017549044710379691731812832434269828624971251152381757053246208933270963402429831136506318936648821436070085089 : Rat) / (55 * 2 ^ 520))⟩
def q11EdgeS002G009082P05AtanShifted : QI := ⟨((19402013057264891899781356096680860970773745735410372021074220968358257911896384055600541387001231130306755223154543170523378013127504975048606955905067662879 : Rat) / (55 * 2 ^ 520)), ((19402013057440928144324245863881713275669671388017549044710379691731812832434269828624971251152381757053246208933270963402429831136506318936648821436070085089 : Rat) / (55 * 2 ^ 520))⟩
def q11EdgeS002G009082P05AtanPositive : QI := ⟨((5285948906563788430029523198725260392235810848236746911595466610094620220032951862936366071863134152099141917382611731044047686738659127239531843381197957026398893548002403 : Rat) / (1049041748046875 * 2 ^ 520)), ((5285948906567146054951070124183573593009163223505318166154234044732515030029168150523769217688869784688736623657973322272312115083868820420915856345083521081540894297400221 : Rat) / (1049041748046875 * 2 ^ 520))⟩
def q11EdgeS002G009082P05AtanValue : QI := ⟨((1614106812055 : Rat) / 1099511627776), ((1614106812057 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2c922f3c70ebdc7c : q11EdgeS002G009082P05AtanSeries.lo = N3.frac (19402013057264891899781356096680860970773745735410372021074220968358257911896384055600541387001231130306755223154543170523378013127504975048606955905067662879) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2baae96b35e9099e : q11EdgeS002G009082P05AtanSeries.hi = N3.frac (19402013057440928144324245863881713275669671388017549044710379691731812832434269828624971251152381757053246208933270963402429831136506318936648821436070085089) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P05AtanSeries_exact : atser q11EdgeS002G009082P05AtanRatio = q11EdgeS002G009082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G009082P05AtanRatio q11EdgeS002G009082P05AtanDown q11EdgeS002G009082P05AtanUp q11EdgeS002G009082P05AtanH0 q11EdgeS002G009082P05AtanP6 q11EdgeS002G009082P05AtanSeries
    q11EdgeS002G009082P05AtanDown_exact q11EdgeS002G009082P05AtanUp_exact q11EdgeS002G009082P05AtanH0_exact q11EdgeS002G009082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P05AtanDown = N3.frac (113401569099) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G009082P05AtanUp = N3.frac (28350392275) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G009082P05AtanH0 = N3.frac (141523341987104240617556630563806577897713892994668447776733791186204190236508057710897755387463294847429711748437841086531) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2b1a82ffa046d041
  have hBridge7 : q11EdgeS002G009082P05AtanP6 = N3.frac (4523022679484732958440588838085136902559602503923264999830532648756606270147523531821901203344305471066563549603174256834103998630801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5755c9ea95227736
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (113401569099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113401569099 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G009082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (113401569099 : Int) * (141523341987104240617556630563806577897713892994668447776733791186204190236508057710897755387463294847429711748437841086531 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (16048969045472009509307770673427126971938328190567186019148349945730571654628709658972651572895418348967011119386125941280626434705569 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanH0) = N3.frac (16048969045472009509307770673427126971938328190567186019148349945730571654628709658972651572895418348967011119386125941280626434705569) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (113401569099 : Int) * (4523022679484732958440588838085136902559602503923264999830532648756606270147523531821901203344305471066563549603174256834103998630801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (512917868923932074302163130408359775300487593314627554471970371457947782376871050717629854672600506765318651598799079516110617580482980991218299 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanP6) = N3.frac (512917868923932074302163130408359775300487593314627554471970371457947782376871050717629854672600506765318651598799079516110617580482980991218299) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (512917868923932074302163130408359775300487593314627554471970371457947782376871050717629854672600506765318651598799079516110617580482980991218299 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (39455220686456313407858702339104598100037507178048273420920797804457521721297773132125373436353885135793742430676852270470047506190998537786023 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanP6) / (13 : Rat)) = N3.frac (39455220686456313407858702339104598100037507178048273420920797804457521721297773132125373436353885135793742430676852270470047506190998537786023) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : ((16048969045472009509307770673427126971938328190567186019148349945730571654628709658972651572895418348967011119386125941280626434705569 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (39455220686456313407858702339104598100037507178048273420920797804457521721297773132125373436353885135793742430676852270470047506190998537786023 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (19402013057264891899781356096680860970773745735410372021074220968358257911896384055600541387001231130306755223154543170523378013127504975048606955905067662879 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanH0) - ((q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanP6) / (13 : Rat))) = N3.frac (19402013057264891899781356096680860970773745735410372021074220968358257911896384055600541387001231130306755223154543170523378013127504975048606955905067662879) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt37 : ((16048969045472009509307770673427126971938328190567186019148349945730571654628709658972651572895418348967011119386125941280626434705569 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (39455220686456313407858702339104598100037507178048273420920797804457521721297773132125373436353885135793742430676852270470047506190998537786023 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (19402013057269231974056866291155725428031047241201376146863806278434559199654874382989884142045764921384754150519480482190752466877256680274287965744224125409 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanH0) + ((q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanP6) / (13 : Rat))) = N3.frac (19402013057269231974056866291155725428031047241201376146863806278434559199654874382989884142045764921384754150519480482190752466877256680274287965744224125409) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((28350392275 : Int) * 1099511627776 - (113401569099 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G009082P05AtanUp - q11EdgeS002G009082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt47 : ((19402013057269231974056866291155725428031047241201376146863806278434559199654874382989884142045764921384754150519480482190752466877256680274287965744224125409 : Int) * 1099511627776 + (1 : Int) * ((55 * 2 ^ 520 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (19402013057440928144324245863881713275669671388017549044710379691731812832434269828624971251152381757053246208933270963402429831136506318936648821436070085089 : Int) * ((55 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanH0) + ((q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G009082P05AtanUp - q11EdgeS002G009082P05AtanDown)) = N3.frac (19402013057440928144324245863881713275669671388017549044710379691731812832434269828624971251152381757053246208933270963402429831136506318936648821436070085089) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G009082P05AtanSeries.lo = N3.frac (19402013057264891899781356096680860970773745735410372021074220968358257911896384055600541387001231130306755223154543170523378013127504975048606955905067662879) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c922f3c70ebdc7c
  have hBridge52 : q11EdgeS002G009082P05AtanSeries.hi = N3.frac (19402013057440928144324245863881713275669671388017549044710379691731812832434269828624971251152381757053246208933270963402429831136506318936648821436070085089) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2baae96b35e9099e
  have hInt53 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt54 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt55 : (19402013057264891899781356096680860970773745735410372021074220968358257911896384055600541387001231130306755223154543170523378013127504975048606955905067662879 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (19402013057264891899781356096680860970773745735410372021074220968358257911896384055600541387001231130306755223154543170523378013127504975048606955905067662879 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanH0) - ((q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanP6) / (13 : Rat))) = q11EdgeS002G009082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt58 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt59 : (19402013057440928144324245863881713275669671388017549044710379691731812832434269828624971251152381757053246208933270963402429831136506318936648821436070085089 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (19402013057440928144324245863881713275669671388017549044710379691731812832434269828624971251152381757053246208933270963402429831136506318936648821436070085089 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanH0) + ((q11EdgeS002G009082P05AtanDown * q11EdgeS002G009082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G009082P05AtanUp - q11EdgeS002G009082P05AtanDown)) = q11EdgeS002G009082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c8131ffbfdebd386 : q11EdgeS002G009082P05AtanShifted.lo = N3.frac (19402013057264891899781356096680860970773745735410372021074220968358257911896384055600541387001231130306755223154543170523378013127504975048606955905067662879) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6b07a85c5e9a82dc : q11EdgeS002G009082P05AtanShifted.hi = N3.frac (19402013057440928144324245863881713275669671388017549044710379691731812832434269828624971251152381757053246208933270963402429831136506318936648821436070085089) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P05AtanShifted_exact : atanS q11EdgeS002G009082P05AtanReduced = q11EdgeS002G009082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G009082P05AtanReduced q11EdgeS002G009082P05AtanRatio q11EdgeS002G009082P05AtanIndex q11EdgeS002G009082P05AtanSeries q11EdgeS002G009082P05AtanShifted
    q11EdgeS002G009082P05AtanIndex_exact q11EdgeS002G009082P05AtanRatio_exact q11EdgeS002G009082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P05AtanSeries.lo = N3.frac (19402013057264891899781356096680860970773745735410372021074220968358257911896384055600541387001231130306755223154543170523378013127504975048606955905067662879) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c922f3c70ebdc7c
  have hBridge5 : q11EdgeS002G009082P05AtanSeries.hi = N3.frac (19402013057440928144324245863881713275669671388017549044710379691731812832434269828624971251152381757053246208933270963402429831136506318936648821436070085089) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2baae96b35e9099e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt8 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt9 : ((0 : Int) * ((55 * 2 ^ 520 : Nat) : Int) + (19402013057264891899781356096680860970773745735410372021074220968358257911896384055600541387001231130306755223154543170523378013127504975048606955905067662879 : Int) * 1) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (19402013057264891899781356096680860970773745735410372021074220968358257911896384055600541387001231130306755223154543170523378013127504975048606955905067662879 : Int) * 1 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G009082P05AtanSeries.lo) = N3.frac (19402013057264891899781356096680860970773745735410372021074220968358257911896384055600541387001231130306755223154543170523378013127504975048606955905067662879) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt13 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : ((0 : Int) * ((55 * 2 ^ 520 : Nat) : Int) + (19402013057440928144324245863881713275669671388017549044710379691731812832434269828624971251152381757053246208933270963402429831136506318936648821436070085089 : Int) * 1) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (19402013057440928144324245863881713275669671388017549044710379691731812832434269828624971251152381757053246208933270963402429831136506318936648821436070085089 : Int) * 1 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G009082P05AtanSeries.hi) = N3.frac (19402013057440928144324245863881713275669671388017549044710379691731812832434269828624971251152381757053246208933270963402429831136506318936648821436070085089) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G009082P05AtanShifted.lo = N3.frac (19402013057264891899781356096680860970773745735410372021074220968358257911896384055600541387001231130306755223154543170523378013127504975048606955905067662879) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8131ffbfdebd386
  have hBridge17 : q11EdgeS002G009082P05AtanShifted.hi = N3.frac (19402013057440928144324245863881713275669671388017549044710379691731812832434269828624971251152381757053246208933270963402429831136506318936648821436070085089) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b07a85c5e9a82dc
  have hInt18 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt19 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt20 : (19402013057264891899781356096680860970773745735410372021074220968358257911896384055600541387001231130306755223154543170523378013127504975048606955905067662879 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (19402013057264891899781356096680860970773745735410372021074220968358257911896384055600541387001231130306755223154543170523378013127504975048606955905067662879 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G009082P05AtanSeries.lo) = q11EdgeS002G009082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt24 : (19402013057440928144324245863881713275669671388017549044710379691731812832434269828624971251152381757053246208933270963402429831136506318936648821436070085089 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (19402013057440928144324245863881713275669671388017549044710379691731812832434269828624971251152381757053246208933270963402429831136506318936648821436070085089 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G009082P05AtanSeries.hi) = q11EdgeS002G009082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G009082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3992172a4ea7e847 : q11EdgeS002G009082P05AtanPositive.lo = N3.frac (5285948906563788430029523198725260392235810848236746911595466610094620220032951862936366071863134152099141917382611731044047686738659127239531843381197957026398893548002403) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3fe4f1bfe00ad170 : q11EdgeS002G009082P05AtanPositive.hi = N3.frac (5285948906567146054951070124183573593009163223505318166154234044732515030029168150523769217688869784688736623657973322272312115083868820420915856345083521081540894297400221) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P05AtanPositive_exact : atanP q11EdgeS002G009082P05AtanMagnitude = q11EdgeS002G009082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G009082P05AtanMagnitude q11EdgeS002G009082P05AtanReduced q11EdgeS002G009082P05AtanShifted q11EdgeS002G009082P05AtanPositive
    q11EdgeS002G009082P05AtanReduced_exact q11EdgeS002G009082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P05AtanMagnitude = N3.frac (238524032976810426493) (24600921831250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24600921831250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24600921831249999999 rfl
  have hInt7 : (1 : Int) * 24600921831250000000 < (238524032976810426493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213923111145560426492 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G009082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G009082P05AtanShifted.lo = N3.frac (19402013057264891899781356096680860970773745735410372021074220968358257911896384055600541387001231130306755223154543170523378013127504975048606955905067662879) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8131ffbfdebd386
  have hBridge24 : q11EdgeS002G009082P05AtanShifted.hi = N3.frac (19402013057440928144324245863881713275669671388017549044710379691731812832434269828624971251152381757053246208933270963402429831136506318936648821436070085089) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b07a85c5e9a82dc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt33 : ((157079632679489661923 : Int) * ((55 * 2 ^ 520 : Nat) : Int) - (19402013057440928144324245863881713275669671388017549044710379691731812832434269828624971251152381757053246208933270963402429831136506318936648821436070085089 : Int) * 100000000000000000000) * (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) = (5285948906563788430029523198725260392235810848236746911595466610094620220032951862936366071863134152099141917382611731044047686738659127239531843381197957026398893548002403 : Int) * 100000000000000000000 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G009082P05AtanShifted.hi) = N3.frac (5285948906563788430029523198725260392235810848236746911595466610094620220032951862936366071863134152099141917382611731044047686738659127239531843381197957026398893548002403) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt42 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt43 : ((314159265358979323847 : Int) * ((55 * 2 ^ 520 : Nat) : Int) - (19402013057264891899781356096680860970773745735410372021074220968358257911896384055600541387001231130306755223154543170523378013127504975048606955905067662879 : Int) * 200000000000000000000) * (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) = (5285948906567146054951070124183573593009163223505318166154234044732515030029168150523769217688869784688736623657973322272312115083868820420915856345083521081540894297400221 : Int) * 200000000000000000000 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G009082P05AtanShifted.lo) = N3.frac (5285948906567146054951070124183573593009163223505318166154234044732515030029168150523769217688869784688736623657973322272312115083868820420915856345083521081540894297400221) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G009082P05AtanPositive.lo = N3.frac (5285948906563788430029523198725260392235810848236746911595466610094620220032951862936366071863134152099141917382611731044047686738659127239531843381197957026398893548002403) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3992172a4ea7e847
  have hBridge46 : q11EdgeS002G009082P05AtanPositive.hi = N3.frac (5285948906567146054951070124183573593009163223505318166154234044732515030029168150523769217688869784688736623657973322272312115083868820420915856345083521081540894297400221) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3fe4f1bfe00ad170
  have hInt47 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt48 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt49 : (5285948906563788430029523198725260392235810848236746911595466610094620220032951862936366071863134152099141917382611731044047686738659127239531843381197957026398893548002403 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) = (5285948906563788430029523198725260392235810848236746911595466610094620220032951862936366071863134152099141917382611731044047686738659127239531843381197957026398893548002403 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G009082P05AtanShifted.hi) = q11EdgeS002G009082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt52 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt53 : (5285948906567146054951070124183573593009163223505318166154234044732515030029168150523769217688869784688736623657973322272312115083868820420915856345083521081540894297400221 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) = (5285948906567146054951070124183573593009163223505318166154234044732515030029168150523769217688869784688736623657973322272312115083868820420915856345083521081540894297400221 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G009082P05AtanShifted.lo) = q11EdgeS002G009082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G009082P05AtanValue_exact : atanI q11EdgeS002G009082P05AtanArgument = q11EdgeS002G009082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G009082P05AtanArgument q11EdgeS002G009082P05AtanMagnitude q11EdgeS002G009082P05AtanPositive q11EdgeS002G009082P05AtanValue
    q11EdgeS002G009082P05AtanMagnitude_exact q11EdgeS002G009082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P05AtanArgument = N3.frac (238524032976810426493) (24600921831250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24600921831250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24600921831249999999 rfl
  have hInt7 : (0 : Int) * 24600921831250000000 ≤ (238524032976810426493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 238524032976810426493 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G009082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G009082P05AtanPositive.lo = N3.frac (5285948906563788430029523198725260392235810848236746911595466610094620220032951862936366071863134152099141917382611731044047686738659127239531843381197957026398893548002403) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3992172a4ea7e847
  have hBridge10 : q11EdgeS002G009082P05AtanPositive.hi = N3.frac (5285948906567146054951070124183573593009163223505318166154234044732515030029168150523769217688869784688736623657973322272312115083868820420915856345083521081540894297400221) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3fe4f1bfe00ad170
  have hInt11 : 0 < ((1049041748046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt12 : (1614106812055 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) ≤ (5285948906563788430029523198725260392235810848236746911595466610094620220032951862936366071863134152099141917382611731044047686738659127239531843381197957026398893548002403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2496276703941127384360566100449360162816678133107628756407528934911154044763159264993877545866715847134803098017182269201057829168531070984567011581096048449466115689545728 rfl
  have hInt13 : (5285948906563788430029523198725260392235810848236746911595466610094620220032951862936366071863134152099141917382611731044047686738659127239531843381197957026398893548002403 : Int) * 1099511627776 < ((1614106812055 : Int)+1) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1104452964744628672653942566060998904621628117539742512024091569994593131281982745377719555691778725731172254523133808909081153031942861374094368767217551550533884310454271 rfl
  have hBridge14 : (rdn q11EdgeS002G009082P05AtanPositive.lo) = N3.frac (1614106812055) 1099511627776 := root129_rdn_cert (1614106812055 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((1049041748046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt16 : ((1614106812057 : Int)-1) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) < (5285948906567146054951070124183573593009163223505318166154234044732515030029168150523769217688869784688736623657973322272312115083868820420915856345083521081540894297400221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2587294678206695633984139647476373271361157156213100198907316102807413634907393994219965465538570931204252999855410980290542648885121253090808467289879115245272836652138495 rfl
  have hInt17 : (5285948906567146054951070124183573593009163223505318166154234044732515030029168150523769217688869784688736623657973322272312115083868820420915856345083521081540894297400221 : Int) * 1099511627776 ≤ (1614106812057 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1013434990479060423030369019033985796077149094434271069524304402098333541137748016151631636019923641661722352684905097819596333315352679267852913058434484754727163347861504 rfl
  have hBridge18 : (rup q11EdgeS002G009082P05AtanPositive.hi) = N3.frac (1614106812057) 1099511627776 := root129_rup_cert (1614106812057 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G009082P05AtanValue.lo = N3.frac (1614106812055) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G009082P05AtanValue.hi = N3.frac (1614106812057) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1614106812055 : Int) * 1099511627776 = (1614106812055 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G009082P05AtanPositive.lo) = q11EdgeS002G009082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1614106812057 : Int) * 1099511627776 = (1614106812057 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G009082P05AtanPositive.hi) = q11EdgeS002G009082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G009082P05 : EV := ⟨⟨((-354998367287 : Rat) / 549755813888), ((-709996734571 : Rat) / 1099511627776)⟩, ⟨((931478765637 : Rat) / 2199023255552), ((931478765639 : Rat) / 2199023255552)⟩, ⟨((1614106812055 : Rat) / 1099511627776), ((1614106812057 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G009082P05AtU_exact : edge q11EdgeS002G009082P05U q11EdgeS002G009082Y = q11EdgeS002G009082P05 := by
  refine q11Edge082_exact q11EdgeS002G009082P05U q11EdgeS002G009082Y q11EdgeS002G009082P05LogArgument q11EdgeS002G009082P05AtanArgument q11EdgeS002G009082P05LogValue q11EdgeS002G009082P05AtanValue q11EdgeS002G009082P05
    q11EdgeS002G009082P05LogArgument_exact q11EdgeS002G009082P05AtanArgument_exact q11EdgeS002G009082P05LogValue_exact q11EdgeS002G009082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P05U = N3.frac (238524032976810426493) (156988604197414722500) := rfl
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
  have hInt17 : 0 < (156988604197414722500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156988604197414722499 rfl
  have hInt18 : (0 : Int) * 156988604197414722500 ≤ (238524032976810426493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 238524032976810426493 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G009082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62795441678965889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62795441678965888 rfl
  have hInt22 : (0 : Int) * 62795441678965889 ≤ (9840368732500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9840368732500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G009082P05LogValue.lo = N3.frac (931478765637) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G009082P05LogValue.hi = N3.frac (931478765639) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (931478765637 : Int) * (2199023255552 : Int) = (931478765637 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P05LogValue.lo) = N3.frac (931478765637) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (931478765639 : Int) * (2199023255552 : Int) = (931478765639 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P05LogValue.hi) = N3.frac (931478765639) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G009082P05AtanValue.lo = N3.frac (1614106812055) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G009082P05AtanValue.hi = N3.frac (1614106812057) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((931478765637 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1267544489915 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1267544489915) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156988604197414722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (69044318297352659034768932864000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (238524032976810426493 : Int) * (-1267544489915 : Int) * (69044318297352659034768932864000 : Int) = (-60467964742411962214544657463619 : Int) * 156988604197414722500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P05LogValue.lo) - (1 : Rat))) = N3.frac (-60467964742411962214544657463619) (69044318297352659034768932864000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9840368732500000 : Int) * (1614106812055 : Int) * (2157634946792270594836529152 : Int) = (496356443883164877196484375 : Int) * 62795441678965889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G009082Y * q11EdgeS002G009082P05AtanValue.lo) = N3.frac (496356443883164877196484375) (2157634946792270594836529152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (69044318297352659034768932864000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (69044318297352659034768932864000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-60467964742411962214544657463619 : Int) * 2157634946792270594836529152 + (496356443883164877196484375 : Int) * 69044318297352659034768932864000) * (69044318297352659034768932864000 : Int) = (-44584558538150686144257157463619 : Int) * 69044318297352659034768932864000 * 2157634946792270594836529152 := rfl
  have hBridge57 : ((q11EdgeS002G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P05AtanValue.lo)) = N3.frac (-44584558538150686144257157463619) (69044318297352659034768932864000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((931478765639 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1267544489913 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1267544489913) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156988604197414722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (345221591486763295173844664320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (238524032976810426493 : Int) * (-1267544489913 : Int) * (345221591486763295173844664320000 : Int) = (-302339823711582763006769666465109 : Int) * 156988604197414722500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P05LogValue.hi) - (1 : Rat))) = N3.frac (-302339823711582763006769666465109) (345221591486763295173844664320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (9840368732500000 : Int) * (1614106812057 : Int) * (2157634946792270594836529152 : Int) = (496356443883779900242265625 : Int) * 62795441678965889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G009082Y * q11EdgeS002G009082P05AtanValue.hi) = N3.frac (496356443883779900242265625) (2157634946792270594836529152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (345221591486763295173844664320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (345221591486763295173844664320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-302339823711582763006769666465109 : Int) * 2157634946792270594836529152 + (496356443883779900242265625 : Int) * 345221591486763295173844664320000) * (345221591486763295173844664320000 : Int) = (-222922792690177978968007166465109 : Int) * 345221591486763295173844664320000 * 2157634946792270594836529152 := rfl
  have hBridge77 : ((q11EdgeS002G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P05AtanValue.hi)) = N3.frac (-222922792690177978968007166465109) (345221591486763295173844664320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (69044318297352659034768932864000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-709996734574 : Int) * 69044318297352659034768932864000 ≤ (-44584558538150686144257157463619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51847544338484706900159450054656 rfl
  have hInt80 : (-44584558538150686144257157463619 : Int) * 1099511627776 < ((-709996734574 : Int)+1) * 69044318297352659034768932864000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17196773958867952134609482809343 rfl
  have hBridge81 : (rdn ((q11EdgeS002G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P05AtanValue.lo))) = N3.frac (-709996734574) 1099511627776 := root129_rdn_cert (-709996734574 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (345221591486763295173844664320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-709996734571 : Int)-1) * 345221591486763295173844664320000 < (-222922792690177978968007166465109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201510432672826503080082371772415 rfl
  have hInt84 : (-222922792690177978968007166465109 : Int) * 1099511627776 ≤ (-709996734571 : Int) * 345221591486763295173844664320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143711158813936792093762292547584 rfl
  have hBridge85 : (rup ((q11EdgeS002G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P05AtanValue.hi))) = N3.frac (-709996734571) 1099511627776 := root129_rup_cert (-709996734571 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G009082P05.g.lo = N3.frac (-354998367287) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-709996734574 : Int) * 549755813888 = (-354998367287 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P05AtanValue.lo))) = q11EdgeS002G009082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G009082P05.g.hi = N3.frac (-709996734571) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-709996734571 : Int) * 1099511627776 = (-709996734571 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P05AtanValue.hi))) = q11EdgeS002G009082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G009082P05.l.lo = N3.frac (931478765637) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (931478765637 : Int) * 2199023255552 = (931478765637 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P05LogValue.lo) = q11EdgeS002G009082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G009082P05.l.hi = N3.frac (931478765639) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (931478765639 : Int) * 2199023255552 = (931478765639 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P05LogValue.hi) = q11EdgeS002G009082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G009082P05.a.lo = N3.frac (1614106812055) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1614106812055 : Int) * 1099511627776 = (1614106812055 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G009082P05AtanValue.lo = q11EdgeS002G009082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G009082P05.a.hi = N3.frac (1614106812057) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1614106812057 : Int) * 1099511627776 = (1614106812057 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G009082P05AtanValue.hi = q11EdgeS002G009082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G009082P05_exact : edge (q11EdgeS002G009082X - pinnedEdge 5) q11EdgeS002G009082Y = q11EdgeS002G009082P05 := by
  rw [q11EdgeS002G009082P05U_exact]
  exact q11EdgeS002G009082P05AtU_exact

end Li2Lean.P0.Q11Data
end
