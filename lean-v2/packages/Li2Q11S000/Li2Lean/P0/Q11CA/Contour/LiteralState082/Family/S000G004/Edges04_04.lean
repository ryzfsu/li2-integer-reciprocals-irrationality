/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G004.Coordinates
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
def q11EdgeS000G004082P04U : Rat := ((82819463811841307891 : Rat) / 50000595632258045000)
def q11EdgeS000G004082P04LogArgument : Rat := ((6859219763837112669811874264169458867881 : Rat) / 2500059563580582286823785467222025000000)
def q11EdgeS000G004082P04AtanArgument : Rat := ((82819463811841307891 : Rat) / 395193315000000000)
theorem q11EdgeS000G004082P04U_exact : q11EdgeS000G004082X - pinnedEdge 4 = q11EdgeS000G004082P04U := by
  have hBridge1 : q11EdgeS000G004082X = N3.frac (120319910536034841641) (50000595632258045000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120319910536034841641 : Int) * 32 - (24 : Int) * 50000595632258045000) * (50000595632258045000 : Int) = (82819463811841307891 : Int) * 50000595632258045000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G004082X - pinnedEdge 4) = N3.frac (82819463811841307891) (50000595632258045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G004082P04U = N3.frac (82819463811841307891) (50000595632258045000) := rfl
  have hInt9 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (82819463811841307891 : Int) * 50000595632258045000 = (82819463811841307891 : Int) * 50000595632258045000 := rfl
  have hBridge12 : (q11EdgeS000G004082X - pinnedEdge 4) = q11EdgeS000G004082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G004082P04LogArgument_exact : q11EdgeS000G004082P04U ^ 2 + q11EdgeS000G004082Y ^ 2 = q11EdgeS000G004082P04LogArgument := by
  have hBridge1 : q11EdgeS000G004082P04U = N3.frac (82819463811841307891) (50000595632258045000) := rfl
  have hInt2 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82819463811841307891 : Int) * (82819463811841307891 : Int) * (2500059563580582286823785467222025000000 : Int) = (6859063586080891980586874264169458867881 : Int) * 50000595632258045000 * 50000595632258045000 := rfl
  have hBridge6 : (q11EdgeS000G004082P04U * q11EdgeS000G004082P04U) = N3.frac (6859063586080891980586874264169458867881) (2500059563580582286823785467222025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P04U ^ 2) = (q11EdgeS000G004082P04U * q11EdgeS000G004082P04U) := pow_two q11EdgeS000G004082P04U
  have hBridge8 : (q11EdgeS000G004082P04U ^ 2) = N3.frac (6859063586080891980586874264169458867881) (2500059563580582286823785467222025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082Y = N3.frac (79038663000000) (10000119126451609) := rfl
  have hInt10 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100002382543223291472951418688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79038663000000 : Int) * (79038663000000 : Int) * (100002382543223291472951418688881 : Int) = (6247110248827569000000000000 : Int) * 10000119126451609 * 10000119126451609 := rfl
  have hBridge14 : (q11EdgeS000G004082Y * q11EdgeS000G004082Y) = N3.frac (6247110248827569000000000000) (100002382543223291472951418688881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G004082Y ^ 2) = (q11EdgeS000G004082Y * q11EdgeS000G004082Y) := pow_two q11EdgeS000G004082Y
  have hBridge16 : (q11EdgeS000G004082Y ^ 2) = N3.frac (6247110248827569000000000000) (100002382543223291472951418688881) := hBridge15.trans hBridge14
  have hInt17 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100002382543223291472951418688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((6859063586080891980586874264169458867881 : Int) * 100002382543223291472951418688881 + (6247110248827569000000000000 : Int) * 2500059563580582286823785467222025000000) * (2500059563580582286823785467222025000000 : Int) = (6859219763837112669811874264169458867881 : Int) * 2500059563580582286823785467222025000000 * 100002382543223291472951418688881 := rfl
  have hBridge21 : ((q11EdgeS000G004082P04U ^ 2) + (q11EdgeS000G004082Y ^ 2)) = N3.frac (6859219763837112669811874264169458867881) (2500059563580582286823785467222025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G004082P04LogArgument = N3.frac (6859219763837112669811874264169458867881) (2500059563580582286823785467222025000000) := rfl
  have hInt23 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6859219763837112669811874264169458867881 : Int) * 2500059563580582286823785467222025000000 = (6859219763837112669811874264169458867881 : Int) * 2500059563580582286823785467222025000000 := rfl
  have hBridge26 : ((q11EdgeS000G004082P04U ^ 2) + (q11EdgeS000G004082Y ^ 2)) = q11EdgeS000G004082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G004082P04AtanArgument_exact : q11EdgeS000G004082P04U / q11EdgeS000G004082Y = q11EdgeS000G004082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G004082P04U = N3.frac (82819463811841307891) (50000595632258045000) := rfl
  have hBridge2 : q11EdgeS000G004082Y = N3.frac (79038663000000) (10000119126451609) := rfl
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79038663000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (82819463811841307891 : Int) * 10000119126451609 * (395193315000000000 : Int) = (82819463811841307891 : Int) * 50000595632258045000 * (79038663000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G004082P04U / q11EdgeS000G004082Y) = N3.frac (82819463811841307891) (395193315000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G004082P04AtanArgument = N3.frac (82819463811841307891) (395193315000000000) := rfl
  have hInt10 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82819463811841307891 : Int) * 395193315000000000 = (82819463811841307891 : Int) * 395193315000000000 := rfl
  have hBridge13 : (q11EdgeS000G004082P04U / q11EdgeS000G004082Y) = q11EdgeS000G004082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G004082P04LogK : Int := 2
def q11EdgeS000G004082P04LogDown : Rat := ((754161220563 : Rat) / 1099511627776)
def q11EdgeS000G004082P04LogUp : Rat := ((188540305141 : Rat) / 274877906944)
def q11EdgeS000G004082P04LogY : Rat := ((-345350407213 : Rat) / 1853672848339)
theorem q11EdgeS000G004082P04LogK_exact : logRed q11EdgeS000G004082P04LogArgument = q11EdgeS000G004082P04LogK := by
  have hBridge1 : q11EdgeS000G004082P04LogArgument = N3.frac (6859219763837112669811874264169458867881) (2500059563580582286823785467222025000000) := rfl
  have hInt2 : (2500059563580582286823785467222025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-294504706770248319370526506522530485479 : Int) * 6859219763837112669811874264169458867881 + (808009750907052547308819071591718438746 : Int) * 2500059563580582286823785467222025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G004082P04LogArgument.num = (6859219763837112669811874264169458867881 : Int) ∧ q11EdgeS000G004082P04LogArgument.den = (2500059563580582286823785467222025000000 : Nat) := N3.canonical hInt2 (-294504706770248319370526506522530485479) (808009750907052547308819071591718438746) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 6859219763837112669811874264169458867881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6859219763837112669811874264169458867881 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6859219763837112669811874264169458867881 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2500059563580582286823785467222025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2500059563580582286823785467222025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2500059563580582286823785467222025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10000238254322329147295141868888100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6859219763837112669811874264169458867881 : Int) * 1 * (10000238254322329147295141868888100000000 : Int) = (6859219763837112669811874264169458867881 : Int) * 2500059563580582286823785467222025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G004082P04LogArgument / pow2z (2 : Int)) = N3.frac (6859219763837112669811874264169458867881) (10000238254322329147295141868888100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10000238254322329147295141868888100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10000238254322329147295141868888099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (6859219763837112669811874264169458867881 : Int) * 3 ≤ (4 : Int) * 10000238254322329147295141868888100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19423293725777978579744944683044023396357 rfl
  have hBridge42 : (q11EdgeS000G004082P04LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (10000238254322329147295141868888100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10000238254322329147295141868888099999999 rfl
  have hInt45 : (2 : Int) * 10000238254322329147295141868888100000000 ≤ (6859219763837112669811874264169458867881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 577182782866679714845339054732176603643 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G004082P04LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G004082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G004082P04LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6859219763837112669811874264169458867881 : Int) - (Nat.log2 2500059563580582286823785467222025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G004082P04LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G004082P04LogDown_exact : rdn (q11EdgeS000G004082P04LogArgument / pow2z q11EdgeS000G004082P04LogK) = q11EdgeS000G004082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G004082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G004082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G004082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P04LogArgument = N3.frac (6859219763837112669811874264169458867881) (2500059563580582286823785467222025000000) := rfl
  have hInt10 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10000238254322329147295141868888100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6859219763837112669811874264169458867881 : Int) * 1 * (10000238254322329147295141868888100000000 : Int) = (6859219763837112669811874264169458867881 : Int) * 2500059563580582286823785467222025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P04LogArgument / pow2z q11EdgeS000G004082P04LogK) = N3.frac (6859219763837112669811874264169458867881) (10000238254322329147295141868888100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10000238254322329147295141868888100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (754161220563 : Int) * 10000238254322329147295141868888100000000 ≤ (6859219763837112669811874264169458867881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9321891155631886049509540862916133862656 rfl
  have hInt18 : (6859219763837112669811874264169458867881 : Int) * 1099511627776 < ((754161220563 : Int)+1) * 10000238254322329147295141868888100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 678347098690443097785601005971966137343 rfl
  have hBridge19 : (rdn (q11EdgeS000G004082P04LogArgument / pow2z q11EdgeS000G004082P04LogK)) = N3.frac (754161220563) 1099511627776 := root129_rdn_cert (754161220563 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G004082P04LogDown = N3.frac (754161220563) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754161220563 : Int) * 1099511627776 = (754161220563 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G004082P04LogArgument / pow2z q11EdgeS000G004082P04LogK)) = q11EdgeS000G004082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G004082P04LogUp_exact : rup (q11EdgeS000G004082P04LogArgument / pow2z q11EdgeS000G004082P04LogK) = q11EdgeS000G004082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G004082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G004082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G004082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P04LogArgument = N3.frac (6859219763837112669811874264169458867881) (2500059563580582286823785467222025000000) := rfl
  have hInt10 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10000238254322329147295141868888100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6859219763837112669811874264169458867881 : Int) * 1 * (10000238254322329147295141868888100000000 : Int) = (6859219763837112669811874264169458867881 : Int) * 2500059563580582286823785467222025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P04LogArgument / pow2z q11EdgeS000G004082P04LogK) = N3.frac (6859219763837112669811874264169458867881) (10000238254322329147295141868888100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10000238254322329147295141868888100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((754161220564 : Int)-1) * 10000238254322329147295141868888100000000 < (6859219763837112669811874264169458867881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9321891155631886049509540862916133862655 rfl
  have hInt18 : (6859219763837112669811874264169458867881 : Int) * 1099511627776 ≤ (754161220564 : Int) * 10000238254322329147295141868888100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 678347098690443097785601005971966137344 rfl
  have hBridge19 : (rup (q11EdgeS000G004082P04LogArgument / pow2z q11EdgeS000G004082P04LogK)) = N3.frac (754161220564) 1099511627776 := root129_rup_cert (754161220564 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G004082P04LogUp = N3.frac (188540305141) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754161220564 : Int) * 274877906944 = (188540305141 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G004082P04LogArgument / pow2z q11EdgeS000G004082P04LogK)) = q11EdgeS000G004082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G004082P04LogY_exact : logCoordinate q11EdgeS000G004082P04LogDown = q11EdgeS000G004082P04LogY := by
  have hBridge1 : q11EdgeS000G004082P04LogDown = N3.frac (754161220563) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((754161220563 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-345350407213 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G004082P04LogDown - (1 : Rat)) = N3.frac (-345350407213) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((754161220563 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1853672848339 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G004082P04LogDown + (1 : Rat)) = N3.frac (1853672848339) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-345350407213 : Int) * 1099511627776 * (1853672848339 : Int) = (-345350407213 : Int) * 1099511627776 * (1853672848339 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G004082P04LogDown - (1 : Rat)) / (q11EdgeS000G004082P04LogDown + (1 : Rat))) = N3.frac (-345350407213) (1853672848339) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G004082P04LogDown = ((q11EdgeS000G004082P04LogDown - (1 : Rat)) / (q11EdgeS000G004082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G004082P04LogDown = N3.frac (-345350407213) (1853672848339) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G004082P04LogY = N3.frac (-345350407213) (1853672848339) := rfl
  have hInt23 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-345350407213 : Int) * 1853672848339 = (-345350407213 : Int) * 1853672848339 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G004082P04LogDown = q11EdgeS000G004082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G004082P04LogH0 : Rat := ((239904331241007738469104404623969265981468840308659775308372054480330066641035216986079136208694611337187274970189103259529684 : Rat) / 237102473957453851108463144786646280280827705814600154067075467730793499237630464779856852974010491023786340378596220510107495)
def q11EdgeS000G004082P04LogH1 : Rat := ((23492328510017475490206374514356844620500181236293195909581484657886166660231448020903362968252663781 : Rat) / 69003307519938359743100524247962215652750300697672545403683379584154496468321730067977371257934310095)
def q11EdgeS000G004082P04LogH2 : Rat := ((4118711795779048151128646415987776534130564031065123643218965249578592815264 : Rat) / 20081850556926652697043156237213698780056586300848918608249104151239121160695)
def q11EdgeS000G004082P04LogH3 : Rat := ((1201325377213597698319084145212882523691415609937375 : Rat) / 8182115188375448226861064281946639372788261147179013)
def q11EdgeS000G004082P04LogH4 : Rat := ((38870535449221098547494452 : Rat) / 340174199838252908210833179)
def q11EdgeS000G004082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G004082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G004082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G004082P04LogP1 : Rat := ((119266903762184922427369 : Rat) / 3436103028669221295058921)
def q11EdgeS000G004082P04LogP2 : Rat := ((14224594333018280003340942112028500043080262161 : Rat) / 11806804023629795421155936914785915400848861684241)
def q11EdgeS000G004082P04LogP3 : Rat := ((1696523323372212226657634243232183257684322104958191672832505001484409 : Rat) / 40569395064498288276854861085280199555669871314846300218685058891392163961)
def q11EdgeS000G004082P04LogP4 : Rat := ((202339083938935766152861906625805450549357162156530336142848296351825624863085987860488389921 : Rat) / 139400621252400726753738432824166092227778385247823324047845211281120194885498444581772467187746081)
def q11EdgeS000G004082P04LogP5 : Rat := ((24132356051473708941006725842063327790884728058178669801551128982053263513242096802271866142185570562792033874147849 : Rat) / 478994896883745153754470999568982384405712536999192230438536298446047473207334272282539096917192911159164323997164081838601)
def q11EdgeS000G004082P04LogP6 : Rat := ((2878191386745895776399419600967141689310178373248844868567364000097797976884594867450163531555824038978448083487553260780251831293470079281 : Rat) / 1645875815899338072015217624721995408510994847770269217043832169778920502279709539690238670809204790278353357536442388560047547693579447074307209521)
theorem q11EdgeS000G004082P04LogH6_exact : hsum (q11EdgeS000G004082P04LogY ^ 2) 6 0 = q11EdgeS000G004082P04LogH6 := by
  have hBridge1 : q11EdgeS000G004082P04LogY = N3.frac (-345350407213) (1853672848339) := rfl
  have hInt2 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345350407213 : Int) * (-345350407213 : Int) * (3436103028669221295058921 : Int) = (119266903762184922427369 : Int) * 1853672848339 * 1853672848339 := rfl
  have hBridge6 : (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogY) = N3.frac (119266903762184922427369) (3436103028669221295058921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P04LogY ^ 2) = (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogY) := pow_two q11EdgeS000G004082P04LogY
  have hBridge8 : (q11EdgeS000G004082P04LogY ^ 2) = N3.frac (119266903762184922427369) (3436103028669221295058921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G004082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G004082P04LogH5_exact : hsum (q11EdgeS000G004082P04LogY ^ 2) 5 1 = q11EdgeS000G004082P04LogH5 := by
  have hBridge1 : q11EdgeS000G004082P04LogY = N3.frac (-345350407213) (1853672848339) := rfl
  have hInt2 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345350407213 : Int) * (-345350407213 : Int) * (3436103028669221295058921 : Int) = (119266903762184922427369 : Int) * 1853672848339 * 1853672848339 := rfl
  have hBridge6 : (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogY) = N3.frac (119266903762184922427369) (3436103028669221295058921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P04LogY ^ 2) = (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogY) := pow_two q11EdgeS000G004082P04LogY
  have hBridge8 : (q11EdgeS000G004082P04LogY ^ 2) = N3.frac (119266903762184922427369) (3436103028669221295058921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119266903762184922427369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3436103028669221295058921 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G004082P04LogY ^ 2) * q11EdgeS000G004082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G004082P04LogY ^ 2) * q11EdgeS000G004082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G004082P04LogY ^ 2) * q11EdgeS000G004082P04LogH6)) = q11EdgeS000G004082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P04LogY ^ 2) 5 0 q11EdgeS000G004082P04LogH6 q11EdgeS000G004082P04LogH5 q11EdgeS000G004082P04LogH6_exact hBridge32
theorem q11EdgeS000G004082P04LogH4_exact : hsum (q11EdgeS000G004082P04LogY ^ 2) 4 2 = q11EdgeS000G004082P04LogH4 := by
  have hBridge1 : q11EdgeS000G004082P04LogY = N3.frac (-345350407213) (1853672848339) := rfl
  have hInt2 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345350407213 : Int) * (-345350407213 : Int) * (3436103028669221295058921 : Int) = (119266903762184922427369 : Int) * 1853672848339 * 1853672848339 := rfl
  have hBridge6 : (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogY) = N3.frac (119266903762184922427369) (3436103028669221295058921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P04LogY ^ 2) = (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogY) := pow_two q11EdgeS000G004082P04LogY
  have hBridge8 : (q11EdgeS000G004082P04LogY ^ 2) = N3.frac (119266903762184922427369) (3436103028669221295058921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P04LogH4 = N3.frac (38870535449221098547494452) (340174199838252908210833179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37797133315361434245648131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119266903762184922427369 : Int) * (1 : Int) * (37797133315361434245648131 : Int) = (119266903762184922427369 : Int) * 3436103028669221295058921 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G004082P04LogY ^ 2) * q11EdgeS000G004082P04LogH5) = N3.frac (119266903762184922427369) (37797133315361434245648131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37797133315361434245648131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (340174199838252908210833179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37797133315361434245648131 + (119266903762184922427369 : Int) * 9) * (340174199838252908210833179 : Int) = (38870535449221098547494452 : Int) * 9 * 37797133315361434245648131 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G004082P04LogY ^ 2) * q11EdgeS000G004082P04LogH5)) = N3.frac (38870535449221098547494452) (340174199838252908210833179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (340174199838252908210833179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (340174199838252908210833179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38870535449221098547494452 : Int) * 340174199838252908210833179 = (38870535449221098547494452 : Int) * 340174199838252908210833179 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G004082P04LogY ^ 2) * q11EdgeS000G004082P04LogH5)) = q11EdgeS000G004082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P04LogY ^ 2) 4 1 q11EdgeS000G004082P04LogH5 q11EdgeS000G004082P04LogH4 q11EdgeS000G004082P04LogH5_exact hBridge32
theorem q11EdgeS000G004082P04LogH3_exact : hsum (q11EdgeS000G004082P04LogY ^ 2) 3 3 = q11EdgeS000G004082P04LogH3 := by
  have hBridge1 : q11EdgeS000G004082P04LogY = N3.frac (-345350407213) (1853672848339) := rfl
  have hInt2 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345350407213 : Int) * (-345350407213 : Int) * (3436103028669221295058921 : Int) = (119266903762184922427369 : Int) * 1853672848339 * 1853672848339 := rfl
  have hBridge6 : (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogY) = N3.frac (119266903762184922427369) (3436103028669221295058921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P04LogY ^ 2) = (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogY) := pow_two q11EdgeS000G004082P04LogY
  have hBridge8 : (q11EdgeS000G004082P04LogY ^ 2) = N3.frac (119266903762184922427369) (3436103028669221295058921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P04LogH3 = N3.frac (1201325377213597698319084145212882523691415609937375) (8182115188375448226861064281946639372788261147179013) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P04LogH4 = N3.frac (38870535449221098547494452) (340174199838252908210833179) := rfl
  have hInt19 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (340174199838252908210833179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1168873598339349746694437754563805624684037306739859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119266903762184922427369 : Int) * (38870535449221098547494452 : Int) * (1168873598339349746694437754563805624684037306739859 : Int) = (4635968410606850232092341521296699858196900456788 : Int) * 3436103028669221295058921 * 340174199838252908210833179 := rfl
  have hBridge23 : ((q11EdgeS000G004082P04LogY ^ 2) * q11EdgeS000G004082P04LogH4) = N3.frac (4635968410606850232092341521296699858196900456788) (1168873598339349746694437754563805624684037306739859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1168873598339349746694437754563805624684037306739859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8182115188375448226861064281946639372788261147179013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1168873598339349746694437754563805624684037306739859 + (4635968410606850232092341521296699858196900456788 : Int) * 7) * (8182115188375448226861064281946639372788261147179013 : Int) = (1201325377213597698319084145212882523691415609937375 : Int) * 7 * 1168873598339349746694437754563805624684037306739859 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G004082P04LogY ^ 2) * q11EdgeS000G004082P04LogH4)) = N3.frac (1201325377213597698319084145212882523691415609937375) (8182115188375448226861064281946639372788261147179013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8182115188375448226861064281946639372788261147179013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8182115188375448226861064281946639372788261147179013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1201325377213597698319084145212882523691415609937375 : Int) * 8182115188375448226861064281946639372788261147179013 = (1201325377213597698319084145212882523691415609937375 : Int) * 8182115188375448226861064281946639372788261147179013 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G004082P04LogY ^ 2) * q11EdgeS000G004082P04LogH4)) = q11EdgeS000G004082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P04LogY ^ 2) 3 2 q11EdgeS000G004082P04LogH4 q11EdgeS000G004082P04LogH3 q11EdgeS000G004082P04LogH4_exact hBridge32
theorem q11EdgeS000G004082P04LogH2_exact : hsum (q11EdgeS000G004082P04LogY ^ 2) 2 4 = q11EdgeS000G004082P04LogH2 := by
  have hBridge1 : q11EdgeS000G004082P04LogY = N3.frac (-345350407213) (1853672848339) := rfl
  have hInt2 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345350407213 : Int) * (-345350407213 : Int) * (3436103028669221295058921 : Int) = (119266903762184922427369 : Int) * 1853672848339 * 1853672848339 := rfl
  have hBridge6 : (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogY) = N3.frac (119266903762184922427369) (3436103028669221295058921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P04LogY ^ 2) = (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogY) := pow_two q11EdgeS000G004082P04LogY
  have hBridge8 : (q11EdgeS000G004082P04LogY ^ 2) = N3.frac (119266903762184922427369) (3436103028669221295058921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P04LogH2 = N3.frac (4118711795779048151128646415987776534130564031065123643218965249578592815264) (20081850556926652697043156237213698780056586300848918608249104151239121160695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P04LogH3 = N3.frac (1201325377213597698319084145212882523691415609937375) (8182115188375448226861064281946639372788261147179013) := rfl
  have hInt19 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8182115188375448226861064281946639372788261147179013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4016370111385330539408631247442739756011317260169783721649820830247824232139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119266903762184922427369 : Int) * (1201325377213597698319084145212882523691415609937375 : Int) * (4016370111385330539408631247442739756011317260169783721649820830247824232139 : Int) = (20468336878743522344003033709007355623849354179067984313828883866153716625 : Int) * 3436103028669221295058921 * 8182115188375448226861064281946639372788261147179013 := rfl
  have hBridge23 : ((q11EdgeS000G004082P04LogY ^ 2) * q11EdgeS000G004082P04LogH3) = N3.frac (20468336878743522344003033709007355623849354179067984313828883866153716625) (4016370111385330539408631247442739756011317260169783721649820830247824232139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4016370111385330539408631247442739756011317260169783721649820830247824232139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20081850556926652697043156237213698780056586300848918608249104151239121160695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4016370111385330539408631247442739756011317260169783721649820830247824232139 + (20468336878743522344003033709007355623849354179067984313828883866153716625 : Int) * 5) * (20081850556926652697043156237213698780056586300848918608249104151239121160695 : Int) = (4118711795779048151128646415987776534130564031065123643218965249578592815264 : Int) * 5 * 4016370111385330539408631247442739756011317260169783721649820830247824232139 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G004082P04LogY ^ 2) * q11EdgeS000G004082P04LogH3)) = N3.frac (4118711795779048151128646415987776534130564031065123643218965249578592815264) (20081850556926652697043156237213698780056586300848918608249104151239121160695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20081850556926652697043156237213698780056586300848918608249104151239121160695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20081850556926652697043156237213698780056586300848918608249104151239121160695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4118711795779048151128646415987776534130564031065123643218965249578592815264 : Int) * 20081850556926652697043156237213698780056586300848918608249104151239121160695 = (4118711795779048151128646415987776534130564031065123643218965249578592815264 : Int) * 20081850556926652697043156237213698780056586300848918608249104151239121160695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G004082P04LogY ^ 2) * q11EdgeS000G004082P04LogH3)) = q11EdgeS000G004082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P04LogY ^ 2) 2 3 q11EdgeS000G004082P04LogH3 q11EdgeS000G004082P04LogH2 q11EdgeS000G004082P04LogH3_exact hBridge32
theorem q11EdgeS000G004082P04LogH1_exact : hsum (q11EdgeS000G004082P04LogY ^ 2) 1 5 = q11EdgeS000G004082P04LogH1 := by
  have hBridge1 : q11EdgeS000G004082P04LogY = N3.frac (-345350407213) (1853672848339) := rfl
  have hInt2 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345350407213 : Int) * (-345350407213 : Int) * (3436103028669221295058921 : Int) = (119266903762184922427369 : Int) * 1853672848339 * 1853672848339 := rfl
  have hBridge6 : (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogY) = N3.frac (119266903762184922427369) (3436103028669221295058921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P04LogY ^ 2) = (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogY) := pow_two q11EdgeS000G004082P04LogY
  have hBridge8 : (q11EdgeS000G004082P04LogY ^ 2) = N3.frac (119266903762184922427369) (3436103028669221295058921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P04LogH1 = N3.frac (23492328510017475490206374514356844620500181236293195909581484657886166660231448020903362968252663781) (69003307519938359743100524247962215652750300697672545403683379584154496468321730067977371257934310095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P04LogH2 = N3.frac (4118711795779048151128646415987776534130564031065123643218965249578592815264) (20081850556926652697043156237213698780056586300848918608249104151239121160695) := rfl
  have hInt19 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20081850556926652697043156237213698780056586300848918608249104151239121160695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69003307519938359743100524247962215652750300697672545403683379584154496468321730067977371257934310095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119266903762184922427369 : Int) * (4118711795779048151128646415987776534130564031065123643218965249578592815264 : Int) * (69003307519938359743100524247962215652750300697672545403683379584154496468321730067977371257934310095 : Int) = (491226003371355575839533098369439402916747670402347441687024796501334504124204664910905882274560416 : Int) * 3436103028669221295058921 * 20081850556926652697043156237213698780056586300848918608249104151239121160695 := rfl
  have hBridge23 : ((q11EdgeS000G004082P04LogY ^ 2) * q11EdgeS000G004082P04LogH2) = N3.frac (491226003371355575839533098369439402916747670402347441687024796501334504124204664910905882274560416) (69003307519938359743100524247962215652750300697672545403683379584154496468321730067977371257934310095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69003307519938359743100524247962215652750300697672545403683379584154496468321730067977371257934310095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69003307519938359743100524247962215652750300697672545403683379584154496468321730067977371257934310095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69003307519938359743100524247962215652750300697672545403683379584154496468321730067977371257934310095 + (491226003371355575839533098369439402916747670402347441687024796501334504124204664910905882274560416 : Int) * 3) * (69003307519938359743100524247962215652750300697672545403683379584154496468321730067977371257934310095 : Int) = (23492328510017475490206374514356844620500181236293195909581484657886166660231448020903362968252663781 : Int) * 3 * 69003307519938359743100524247962215652750300697672545403683379584154496468321730067977371257934310095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G004082P04LogY ^ 2) * q11EdgeS000G004082P04LogH2)) = N3.frac (23492328510017475490206374514356844620500181236293195909581484657886166660231448020903362968252663781) (69003307519938359743100524247962215652750300697672545403683379584154496468321730067977371257934310095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69003307519938359743100524247962215652750300697672545403683379584154496468321730067977371257934310095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69003307519938359743100524247962215652750300697672545403683379584154496468321730067977371257934310095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23492328510017475490206374514356844620500181236293195909581484657886166660231448020903362968252663781 : Int) * 69003307519938359743100524247962215652750300697672545403683379584154496468321730067977371257934310095 = (23492328510017475490206374514356844620500181236293195909581484657886166660231448020903362968252663781 : Int) * 69003307519938359743100524247962215652750300697672545403683379584154496468321730067977371257934310095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G004082P04LogY ^ 2) * q11EdgeS000G004082P04LogH2)) = q11EdgeS000G004082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P04LogY ^ 2) 1 4 q11EdgeS000G004082P04LogH2 q11EdgeS000G004082P04LogH1 q11EdgeS000G004082P04LogH2_exact hBridge32
theorem q11EdgeS000G004082P04LogH0_exact : hsum (q11EdgeS000G004082P04LogY ^ 2) 0 6 = q11EdgeS000G004082P04LogH0 := by
  have hBridge1 : q11EdgeS000G004082P04LogY = N3.frac (-345350407213) (1853672848339) := rfl
  have hInt2 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345350407213 : Int) * (-345350407213 : Int) * (3436103028669221295058921 : Int) = (119266903762184922427369 : Int) * 1853672848339 * 1853672848339 := rfl
  have hBridge6 : (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogY) = N3.frac (119266903762184922427369) (3436103028669221295058921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P04LogY ^ 2) = (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogY) := pow_two q11EdgeS000G004082P04LogY
  have hBridge8 : (q11EdgeS000G004082P04LogY ^ 2) = N3.frac (119266903762184922427369) (3436103028669221295058921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P04LogH0 = N3.frac (239904331241007738469104404623969265981468840308659775308372054480330066641035216986079136208694611337187274970189103259529684) (237102473957453851108463144786646280280827705814600154067075467730793499237630464779856852974010491023786340378596220510107495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P04LogH1 = N3.frac (23492328510017475490206374514356844620500181236293195909581484657886166660231448020903362968252663781) (69003307519938359743100524247962215652750300697672545403683379584154496468321730067977371257934310095) := rfl
  have hInt19 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69003307519938359743100524247962215652750300697672545403683379584154496468321730067977371257934310095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (237102473957453851108463144786646280280827705814600154067075467730793499237630464779856852974010491023786340378596220510107495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119266903762184922427369 : Int) * (23492328510017475490206374514356844620500181236293195909581484657886166660231448020903362968252663781 : Int) * (237102473957453851108463144786646280280827705814600154067075467730793499237630464779856852974010491023786340378596220510107495 : Int) = (2801857283553887360641259837322985700641134494059621241296586749536567403404752206222283234684120313400934591592882749422189 : Int) * 3436103028669221295058921 * 69003307519938359743100524247962215652750300697672545403683379584154496468321730067977371257934310095 := rfl
  have hBridge23 : ((q11EdgeS000G004082P04LogY ^ 2) * q11EdgeS000G004082P04LogH1) = N3.frac (2801857283553887360641259837322985700641134494059621241296586749536567403404752206222283234684120313400934591592882749422189) (237102473957453851108463144786646280280827705814600154067075467730793499237630464779856852974010491023786340378596220510107495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (237102473957453851108463144786646280280827705814600154067075467730793499237630464779856852974010491023786340378596220510107495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (237102473957453851108463144786646280280827705814600154067075467730793499237630464779856852974010491023786340378596220510107495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 237102473957453851108463144786646280280827705814600154067075467730793499237630464779856852974010491023786340378596220510107495 + (2801857283553887360641259837322985700641134494059621241296586749536567403404752206222283234684120313400934591592882749422189 : Int) * 1) * (237102473957453851108463144786646280280827705814600154067075467730793499237630464779856852974010491023786340378596220510107495 : Int) = (239904331241007738469104404623969265981468840308659775308372054480330066641035216986079136208694611337187274970189103259529684 : Int) * 1 * 237102473957453851108463144786646280280827705814600154067075467730793499237630464779856852974010491023786340378596220510107495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G004082P04LogY ^ 2) * q11EdgeS000G004082P04LogH1)) = N3.frac (239904331241007738469104404623969265981468840308659775308372054480330066641035216986079136208694611337187274970189103259529684) (237102473957453851108463144786646280280827705814600154067075467730793499237630464779856852974010491023786340378596220510107495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (237102473957453851108463144786646280280827705814600154067075467730793499237630464779856852974010491023786340378596220510107495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (237102473957453851108463144786646280280827705814600154067075467730793499237630464779856852974010491023786340378596220510107495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (239904331241007738469104404623969265981468840308659775308372054480330066641035216986079136208694611337187274970189103259529684 : Int) * 237102473957453851108463144786646280280827705814600154067075467730793499237630464779856852974010491023786340378596220510107495 = (239904331241007738469104404623969265981468840308659775308372054480330066641035216986079136208694611337187274970189103259529684 : Int) * 237102473957453851108463144786646280280827705814600154067075467730793499237630464779856852974010491023786340378596220510107495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G004082P04LogY ^ 2) * q11EdgeS000G004082P04LogH1)) = q11EdgeS000G004082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P04LogY ^ 2) 0 5 q11EdgeS000G004082P04LogH1 q11EdgeS000G004082P04LogH0 q11EdgeS000G004082P04LogH1_exact hBridge32
theorem q11EdgeS000G004082P04LogP0_exact : (q11EdgeS000G004082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G004082P04LogP0 := by
  have hBridge1 : q11EdgeS000G004082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G004082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G004082P04LogP1_exact : (q11EdgeS000G004082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G004082P04LogP1 := by
  have hBridge1 : q11EdgeS000G004082P04LogP1 = N3.frac (119266903762184922427369) (3436103028669221295058921) := rfl
  have hBridge2 : q11EdgeS000G004082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G004082P04LogY = N3.frac (-345350407213) (1853672848339) := rfl
  have hInt4 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345350407213 : Int) * (-345350407213 : Int) * (3436103028669221295058921 : Int) = (119266903762184922427369 : Int) * 1853672848339 * 1853672848339 := rfl
  have hBridge8 : (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogY) = N3.frac (119266903762184922427369) (3436103028669221295058921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P04LogY ^ 2) = (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogY) := pow_two q11EdgeS000G004082P04LogY
  have hBridge10 : (q11EdgeS000G004082P04LogY ^ 2) = N3.frac (119266903762184922427369) (3436103028669221295058921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (119266903762184922427369 : Int) * (3436103028669221295058921 : Int) = (119266903762184922427369 : Int) * 1 * 3436103028669221295058921 := rfl
  have hBridge15 : (q11EdgeS000G004082P04LogP0 * (q11EdgeS000G004082P04LogY ^ 2)) = N3.frac (119266903762184922427369) (3436103028669221295058921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119266903762184922427369 : Int) * 3436103028669221295058921 = (119266903762184922427369 : Int) * 3436103028669221295058921 := rfl
  have hBridge19 : (q11EdgeS000G004082P04LogP0 * (q11EdgeS000G004082P04LogY ^ 2)) = q11EdgeS000G004082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P04LogY ^ 2) 0 q11EdgeS000G004082P04LogP0 q11EdgeS000G004082P04LogP1 q11EdgeS000G004082P04LogP0_exact hBridge19
theorem q11EdgeS000G004082P04LogP2_exact : (q11EdgeS000G004082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G004082P04LogP2 := by
  have hBridge1 : q11EdgeS000G004082P04LogP2 = N3.frac (14224594333018280003340942112028500043080262161) (11806804023629795421155936914785915400848861684241) := rfl
  have hBridge2 : q11EdgeS000G004082P04LogP1 = N3.frac (119266903762184922427369) (3436103028669221295058921) := rfl
  have hBridge3 : q11EdgeS000G004082P04LogY = N3.frac (-345350407213) (1853672848339) := rfl
  have hInt4 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345350407213 : Int) * (-345350407213 : Int) * (3436103028669221295058921 : Int) = (119266903762184922427369 : Int) * 1853672848339 * 1853672848339 := rfl
  have hBridge8 : (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogY) = N3.frac (119266903762184922427369) (3436103028669221295058921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P04LogY ^ 2) = (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogY) := pow_two q11EdgeS000G004082P04LogY
  have hBridge10 : (q11EdgeS000G004082P04LogY ^ 2) = N3.frac (119266903762184922427369) (3436103028669221295058921) := hBridge9.trans hBridge8
  have hInt11 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11806804023629795421155936914785915400848861684241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119266903762184922427369 : Int) * (119266903762184922427369 : Int) * (11806804023629795421155936914785915400848861684241 : Int) = (14224594333018280003340942112028500043080262161 : Int) * 3436103028669221295058921 * 3436103028669221295058921 := rfl
  have hBridge15 : (q11EdgeS000G004082P04LogP1 * (q11EdgeS000G004082P04LogY ^ 2)) = N3.frac (14224594333018280003340942112028500043080262161) (11806804023629795421155936914785915400848861684241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11806804023629795421155936914785915400848861684241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11806804023629795421155936914785915400848861684241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14224594333018280003340942112028500043080262161 : Int) * 11806804023629795421155936914785915400848861684241 = (14224594333018280003340942112028500043080262161 : Int) * 11806804023629795421155936914785915400848861684241 := rfl
  have hBridge19 : (q11EdgeS000G004082P04LogP1 * (q11EdgeS000G004082P04LogY ^ 2)) = q11EdgeS000G004082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P04LogY ^ 2) 1 q11EdgeS000G004082P04LogP1 q11EdgeS000G004082P04LogP2 q11EdgeS000G004082P04LogP1_exact hBridge19
theorem q11EdgeS000G004082P04LogP3_exact : (q11EdgeS000G004082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G004082P04LogP3 := by
  have hBridge1 : q11EdgeS000G004082P04LogP3 = N3.frac (1696523323372212226657634243232183257684322104958191672832505001484409) (40569395064498288276854861085280199555669871314846300218685058891392163961) := rfl
  have hBridge2 : q11EdgeS000G004082P04LogP2 = N3.frac (14224594333018280003340942112028500043080262161) (11806804023629795421155936914785915400848861684241) := rfl
  have hBridge3 : q11EdgeS000G004082P04LogY = N3.frac (-345350407213) (1853672848339) := rfl
  have hInt4 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345350407213 : Int) * (-345350407213 : Int) * (3436103028669221295058921 : Int) = (119266903762184922427369 : Int) * 1853672848339 * 1853672848339 := rfl
  have hBridge8 : (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogY) = N3.frac (119266903762184922427369) (3436103028669221295058921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P04LogY ^ 2) = (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogY) := pow_two q11EdgeS000G004082P04LogY
  have hBridge10 : (q11EdgeS000G004082P04LogY ^ 2) = N3.frac (119266903762184922427369) (3436103028669221295058921) := hBridge9.trans hBridge8
  have hInt11 : (11806804023629795421155936914785915400848861684241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40569395064498288276854861085280199555669871314846300218685058891392163961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14224594333018280003340942112028500043080262161 : Int) * (119266903762184922427369 : Int) * (40569395064498288276854861085280199555669871314846300218685058891392163961 : Int) = (1696523323372212226657634243232183257684322104958191672832505001484409 : Int) * 11806804023629795421155936914785915400848861684241 * 3436103028669221295058921 := rfl
  have hBridge15 : (q11EdgeS000G004082P04LogP2 * (q11EdgeS000G004082P04LogY ^ 2)) = N3.frac (1696523323372212226657634243232183257684322104958191672832505001484409) (40569395064498288276854861085280199555669871314846300218685058891392163961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40569395064498288276854861085280199555669871314846300218685058891392163961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40569395064498288276854861085280199555669871314846300218685058891392163961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1696523323372212226657634243232183257684322104958191672832505001484409 : Int) * 40569395064498288276854861085280199555669871314846300218685058891392163961 = (1696523323372212226657634243232183257684322104958191672832505001484409 : Int) * 40569395064498288276854861085280199555669871314846300218685058891392163961 := rfl
  have hBridge19 : (q11EdgeS000G004082P04LogP2 * (q11EdgeS000G004082P04LogY ^ 2)) = q11EdgeS000G004082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P04LogY ^ 2) 2 q11EdgeS000G004082P04LogP2 q11EdgeS000G004082P04LogP3 q11EdgeS000G004082P04LogP2_exact hBridge19
theorem q11EdgeS000G004082P04LogP4_exact : (q11EdgeS000G004082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G004082P04LogP4 := by
  have hBridge1 : q11EdgeS000G004082P04LogP4 = N3.frac (202339083938935766152861906625805450549357162156530336142848296351825624863085987860488389921) (139400621252400726753738432824166092227778385247823324047845211281120194885498444581772467187746081) := rfl
  have hBridge2 : q11EdgeS000G004082P04LogP3 = N3.frac (1696523323372212226657634243232183257684322104958191672832505001484409) (40569395064498288276854861085280199555669871314846300218685058891392163961) := rfl
  have hBridge3 : q11EdgeS000G004082P04LogY = N3.frac (-345350407213) (1853672848339) := rfl
  have hInt4 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345350407213 : Int) * (-345350407213 : Int) * (3436103028669221295058921 : Int) = (119266903762184922427369 : Int) * 1853672848339 * 1853672848339 := rfl
  have hBridge8 : (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogY) = N3.frac (119266903762184922427369) (3436103028669221295058921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P04LogY ^ 2) = (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogY) := pow_two q11EdgeS000G004082P04LogY
  have hBridge10 : (q11EdgeS000G004082P04LogY ^ 2) = N3.frac (119266903762184922427369) (3436103028669221295058921) := hBridge9.trans hBridge8
  have hInt11 : (40569395064498288276854861085280199555669871314846300218685058891392163961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139400621252400726753738432824166092227778385247823324047845211281120194885498444581772467187746081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1696523323372212226657634243232183257684322104958191672832505001484409 : Int) * (119266903762184922427369 : Int) * (139400621252400726753738432824166092227778385247823324047845211281120194885498444581772467187746081 : Int) = (202339083938935766152861906625805450549357162156530336142848296351825624863085987860488389921 : Int) * 40569395064498288276854861085280199555669871314846300218685058891392163961 * 3436103028669221295058921 := rfl
  have hBridge15 : (q11EdgeS000G004082P04LogP3 * (q11EdgeS000G004082P04LogY ^ 2)) = N3.frac (202339083938935766152861906625805450549357162156530336142848296351825624863085987860488389921) (139400621252400726753738432824166092227778385247823324047845211281120194885498444581772467187746081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (139400621252400726753738432824166092227778385247823324047845211281120194885498444581772467187746081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139400621252400726753738432824166092227778385247823324047845211281120194885498444581772467187746081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (202339083938935766152861906625805450549357162156530336142848296351825624863085987860488389921 : Int) * 139400621252400726753738432824166092227778385247823324047845211281120194885498444581772467187746081 = (202339083938935766152861906625805450549357162156530336142848296351825624863085987860488389921 : Int) * 139400621252400726753738432824166092227778385247823324047845211281120194885498444581772467187746081 := rfl
  have hBridge19 : (q11EdgeS000G004082P04LogP3 * (q11EdgeS000G004082P04LogY ^ 2)) = q11EdgeS000G004082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P04LogY ^ 2) 3 q11EdgeS000G004082P04LogP3 q11EdgeS000G004082P04LogP4 q11EdgeS000G004082P04LogP3_exact hBridge19
theorem q11EdgeS000G004082P04LogP5_exact : (q11EdgeS000G004082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G004082P04LogP5 := by
  have hBridge1 : q11EdgeS000G004082P04LogP5 = N3.frac (24132356051473708941006725842063327790884728058178669801551128982053263513242096802271866142185570562792033874147849) (478994896883745153754470999568982384405712536999192230438536298446047473207334272282539096917192911159164323997164081838601) := rfl
  have hBridge2 : q11EdgeS000G004082P04LogP4 = N3.frac (202339083938935766152861906625805450549357162156530336142848296351825624863085987860488389921) (139400621252400726753738432824166092227778385247823324047845211281120194885498444581772467187746081) := rfl
  have hBridge3 : q11EdgeS000G004082P04LogY = N3.frac (-345350407213) (1853672848339) := rfl
  have hInt4 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345350407213 : Int) * (-345350407213 : Int) * (3436103028669221295058921 : Int) = (119266903762184922427369 : Int) * 1853672848339 * 1853672848339 := rfl
  have hBridge8 : (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogY) = N3.frac (119266903762184922427369) (3436103028669221295058921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P04LogY ^ 2) = (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogY) := pow_two q11EdgeS000G004082P04LogY
  have hBridge10 : (q11EdgeS000G004082P04LogY ^ 2) = N3.frac (119266903762184922427369) (3436103028669221295058921) := hBridge9.trans hBridge8
  have hInt11 : (139400621252400726753738432824166092227778385247823324047845211281120194885498444581772467187746081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (478994896883745153754470999568982384405712536999192230438536298446047473207334272282539096917192911159164323997164081838601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (202339083938935766152861906625805450549357162156530336142848296351825624863085987860488389921 : Int) * (119266903762184922427369 : Int) * (478994896883745153754470999568982384405712536999192230438536298446047473207334272282539096917192911159164323997164081838601 : Int) = (24132356051473708941006725842063327790884728058178669801551128982053263513242096802271866142185570562792033874147849 : Int) * 139400621252400726753738432824166092227778385247823324047845211281120194885498444581772467187746081 * 3436103028669221295058921 := rfl
  have hBridge15 : (q11EdgeS000G004082P04LogP4 * (q11EdgeS000G004082P04LogY ^ 2)) = N3.frac (24132356051473708941006725842063327790884728058178669801551128982053263513242096802271866142185570562792033874147849) (478994896883745153754470999568982384405712536999192230438536298446047473207334272282539096917192911159164323997164081838601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (478994896883745153754470999568982384405712536999192230438536298446047473207334272282539096917192911159164323997164081838601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (478994896883745153754470999568982384405712536999192230438536298446047473207334272282539096917192911159164323997164081838601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24132356051473708941006725842063327790884728058178669801551128982053263513242096802271866142185570562792033874147849 : Int) * 478994896883745153754470999568982384405712536999192230438536298446047473207334272282539096917192911159164323997164081838601 = (24132356051473708941006725842063327790884728058178669801551128982053263513242096802271866142185570562792033874147849 : Int) * 478994896883745153754470999568982384405712536999192230438536298446047473207334272282539096917192911159164323997164081838601 := rfl
  have hBridge19 : (q11EdgeS000G004082P04LogP4 * (q11EdgeS000G004082P04LogY ^ 2)) = q11EdgeS000G004082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P04LogY ^ 2) 4 q11EdgeS000G004082P04LogP4 q11EdgeS000G004082P04LogP5 q11EdgeS000G004082P04LogP4_exact hBridge19
theorem q11EdgeS000G004082P04LogP6_exact : (q11EdgeS000G004082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G004082P04LogP6 := by
  have hBridge1 : q11EdgeS000G004082P04LogP6 = N3.frac (2878191386745895776399419600967141689310178373248844868567364000097797976884594867450163531555824038978448083487553260780251831293470079281) (1645875815899338072015217624721995408510994847770269217043832169778920502279709539690238670809204790278353357536442388560047547693579447074307209521) := rfl
  have hBridge2 : q11EdgeS000G004082P04LogP5 = N3.frac (24132356051473708941006725842063327790884728058178669801551128982053263513242096802271866142185570562792033874147849) (478994896883745153754470999568982384405712536999192230438536298446047473207334272282539096917192911159164323997164081838601) := rfl
  have hBridge3 : q11EdgeS000G004082P04LogY = N3.frac (-345350407213) (1853672848339) := rfl
  have hInt4 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345350407213 : Int) * (-345350407213 : Int) * (3436103028669221295058921 : Int) = (119266903762184922427369 : Int) * 1853672848339 * 1853672848339 := rfl
  have hBridge8 : (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogY) = N3.frac (119266903762184922427369) (3436103028669221295058921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P04LogY ^ 2) = (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogY) := pow_two q11EdgeS000G004082P04LogY
  have hBridge10 : (q11EdgeS000G004082P04LogY ^ 2) = N3.frac (119266903762184922427369) (3436103028669221295058921) := hBridge9.trans hBridge8
  have hInt11 : (478994896883745153754470999568982384405712536999192230438536298446047473207334272282539096917192911159164323997164081838601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1645875815899338072015217624721995408510994847770269217043832169778920502279709539690238670809204790278353357536442388560047547693579447074307209521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24132356051473708941006725842063327790884728058178669801551128982053263513242096802271866142185570562792033874147849 : Int) * (119266903762184922427369 : Int) * (1645875815899338072015217624721995408510994847770269217043832169778920502279709539690238670809204790278353357536442388560047547693579447074307209521 : Int) = (2878191386745895776399419600967141689310178373248844868567364000097797976884594867450163531555824038978448083487553260780251831293470079281 : Int) * 478994896883745153754470999568982384405712536999192230438536298446047473207334272282539096917192911159164323997164081838601 * 3436103028669221295058921 := rfl
  have hBridge15 : (q11EdgeS000G004082P04LogP5 * (q11EdgeS000G004082P04LogY ^ 2)) = N3.frac (2878191386745895776399419600967141689310178373248844868567364000097797976884594867450163531555824038978448083487553260780251831293470079281) (1645875815899338072015217624721995408510994847770269217043832169778920502279709539690238670809204790278353357536442388560047547693579447074307209521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1645875815899338072015217624721995408510994847770269217043832169778920502279709539690238670809204790278353357536442388560047547693579447074307209521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1645875815899338072015217624721995408510994847770269217043832169778920502279709539690238670809204790278353357536442388560047547693579447074307209521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2878191386745895776399419600967141689310178373248844868567364000097797976884594867450163531555824038978448083487553260780251831293470079281 : Int) * 1645875815899338072015217624721995408510994847770269217043832169778920502279709539690238670809204790278353357536442388560047547693579447074307209521 = (2878191386745895776399419600967141689310178373248844868567364000097797976884594867450163531555824038978448083487553260780251831293470079281 : Int) * 1645875815899338072015217624721995408510994847770269217043832169778920502279709539690238670809204790278353357536442388560047547693579447074307209521 := rfl
  have hBridge19 : (q11EdgeS000G004082P04LogP5 * (q11EdgeS000G004082P04LogY ^ 2)) = q11EdgeS000G004082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P04LogY ^ 2) 5 q11EdgeS000G004082P04LogP5 q11EdgeS000G004082P04LogP6 q11EdgeS000G004082P04LogP5_exact hBridge19
def q11EdgeS000G004082P04LogPositive : QI := ⟨((554857075365 : Rat) / 549755813888), ((1109714152217 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G004082P04LogPositive_exact : logPos q11EdgeS000G004082P04LogArgument q11EdgeS000G004082P04LogK = q11EdgeS000G004082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G004082P04LogArgument q11EdgeS000G004082P04LogK q11EdgeS000G004082P04LogDown q11EdgeS000G004082P04LogUp q11EdgeS000G004082P04LogY q11EdgeS000G004082P04LogH0 q11EdgeS000G004082P04LogP6 q11EdgeS000G004082P04LogPositive
    q11EdgeS000G004082P04LogDown_exact q11EdgeS000G004082P04LogUp_exact q11EdgeS000G004082P04LogY_exact q11EdgeS000G004082P04LogH0_exact q11EdgeS000G004082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P04LogDown = N3.frac (754161220563) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G004082P04LogUp = N3.frac (188540305141) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G004082P04LogY = N3.frac (-345350407213) (1853672848339) := rfl
  have hBridge7 : q11EdgeS000G004082P04LogH0 = N3.frac (239904331241007738469104404623969265981468840308659775308372054480330066641035216986079136208694611337187274970189103259529684) (237102473957453851108463144786646280280827705814600154067075467730793499237630464779856852974010491023786340378596220510107495) := rfl
  have hBridge8 : q11EdgeS000G004082P04LogP6 = N3.frac (2878191386745895776399419600967141689310178373248844868567364000097797976884594867450163531555824038978448083487553260780251831293470079281) (1645875815899338072015217624721995408510994847770269217043832169778920502279709539690238670809204790278353357536442388560047547693579447074307209521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (754161220563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754161220562 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G004082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1853672848339 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1853672848338 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-345350407213 : Int) * 1 < (0 : Int) * 1853672848339 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345350407212 rfl
  have hBridge16 : q11EdgeS000G004082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G004082P04LogY) = N3.frac (345350407213) (1853672848339) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-345350407213) (1853672848339))
  have hInt18 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (237102473957453851108463144786646280280827705814600154067075467730793499237630464779856852974010491023786340378596220510107495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (439510418248937049684369690025467968819441222249856619841904017528210666592443288661597673245022770036130017770153423703351091795722200805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-345350407213 : Int) * (239904331241007738469104404623969265981468840308659775308372054480330066641035216986079136208694611337187274970189103259529684 : Int) * (439510418248937049684369690025467968819441222249856619841904017528210666592443288661597673245022770036130017770153423703351091795722200805 : Int) = (-82851058486244460124789411356299706147096972112466522013019371662891409613128939282016244241915976976456391860996609246293881992261210692 : Int) * 1853672848339 * 237102473957453851108463144786646280280827705814600154067075467730793499237630464779856852974010491023786340378596220510107495 := rfl
  have hBridge22 : (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogH0) = N3.frac (-82851058486244460124789411356299706147096972112466522013019371662891409613128939282016244241915976976456391860996609246293881992261210692) (439510418248937049684369690025467968819441222249856619841904017528210666592443288661597673245022770036130017770153423703351091795722200805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (439510418248937049684369690025467968819441222249856619841904017528210666592443288661597673245022770036130017770153423703351091795722200805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (439510418248937049684369690025467968819441222249856619841904017528210666592443288661597673245022770036130017770153423703351091795722200805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-82851058486244460124789411356299706147096972112466522013019371662891409613128939282016244241915976976456391860996609246293881992261210692 : Int) * (439510418248937049684369690025467968819441222249856619841904017528210666592443288661597673245022770036130017770153423703351091795722200805 : Int) = (-165702116972488920249578822712599412294193944224933044026038743325782819226257878564032488483831953952912783721993218492587763984522421384 : Int) * 1 * 439510418248937049684369690025467968819441222249856619841904017528210666592443288661597673245022770036130017770153423703351091795722200805 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogH0)) = N3.frac (-165702116972488920249578822712599412294193944224933044026038743325782819226257878564032488483831953952912783721993218492587763984522421384) (439510418248937049684369690025467968819441222249856619841904017528210666592443288661597673245022770036130017770153423703351091795722200805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1645875815899338072015217624721995408510994847770269217043832169778920502279709539690238670809204790278353357536442388560047547693579447074307209521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3050915311670401586857153160171375211918255702264868642678491783565970203381473725323195288673624017614838404919301214394879926470429363640619745257914929835619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (345350407213 : Int) * (2878191386745895776399419600967141689310178373248844868567364000097797976884594867450163531555824038978448083487553260780251831293470079281 : Int) * (3050915311670401586857153160171375211918255702264868642678491783565970203381473725323195288673624017614838404919301214394879926470429363640619745257914929835619 : Int) = (993984567449644277335996354130856351035938830267154481141604621355771103141702398580443734606246007302981430163205939827485952045888868387524744253853 : Int) * 1853672848339 * 1645875815899338072015217624721995408510994847770269217043832169778920502279709539690238670809204790278353357536442388560047547693579447074307209521 := rfl
  have hBridge32 : ((-q11EdgeS000G004082P04LogY) * q11EdgeS000G004082P04LogP6) = N3.frac (993984567449644277335996354130856351035938830267154481141604621355771103141702398580443734606246007302981430163205939827485952045888868387524744253853) (3050915311670401586857153160171375211918255702264868642678491783565970203381473725323195288673624017614838404919301214394879926470429363640619745257914929835619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1853672848339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-345350407213 : Int) * (-345350407213 : Int) * (3436103028669221295058921 : Int) = (119266903762184922427369 : Int) * 1853672848339 * 1853672848339 := rfl
  have hBridge37 : (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogY) = N3.frac (119266903762184922427369) (3436103028669221295058921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G004082P04LogY ^ 2) = (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogY) := pow_two q11EdgeS000G004082P04LogY
  have hBridge39 : (q11EdgeS000G004082P04LogY ^ 2) = N3.frac (119266903762184922427369) (3436103028669221295058921) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3436103028669221295058921 - (119266903762184922427369 : Int) * 1) * (3436103028669221295058921 : Int) = (3316836124907036372631552 : Int) * 1 * 3436103028669221295058921 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G004082P04LogY ^ 2)) = N3.frac (3316836124907036372631552) (3436103028669221295058921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3050915311670401586857153160171375211918255702264868642678491783565970203381473725323195288673624017614838404919301214394879926470429363640619745257914929835619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3436103028669221295058921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2945018247517323568681600654778185372393851272663023083742977339503482039679480125272393212615343151440398145909109303963527752373603510889162623603625508732928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3316836124907036372631552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (993984567449644277335996354130856351035938830267154481141604621355771103141702398580443734606246007302981430163205939827485952045888868387524744253853 : Int) * 3436103028669221295058921 * (2945018247517323568681600654778185372393851272663023083742977339503482039679480125272393212615343151440398145909109303963527752373603510889162623603625508732928 : Int) = (993984567449644277335996354130856351035938830267154481141604621355771103141702398580443734606246007302981430163205939827485952045888868387524744253853 : Int) * 3050915311670401586857153160171375211918255702264868642678491783565970203381473725323195288673624017614838404919301214394879926470429363640619745257914929835619 * (3316836124907036372631552 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G004082P04LogY) * q11EdgeS000G004082P04LogP6) / ((1 : Rat) - (q11EdgeS000G004082P04LogY ^ 2))) = N3.frac (993984567449644277335996354130856351035938830267154481141604621355771103141702398580443734606246007302981430163205939827485952045888868387524744253853) (2945018247517323568681600654778185372393851272663023083742977339503482039679480125272393212615343151440398145909109303963527752373603510889162623603625508732928) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2945018247517323568681600654778185372393851272663023083742977339503482039679480125272393212615343151440398145909109303963527752373603510889162623603625508732928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1472509123758661784340800327389092686196925636331511541871488669751741019839740062636196606307671575720199072954554651981763876186801755444581311801812754366464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (993984567449644277335996354130856351035938830267154481141604621355771103141702398580443734606246007302981430163205939827485952045888868387524744253853 : Int) * (1472509123758661784340800327389092686196925636331511541871488669751741019839740062636196606307671575720199072954554651981763876186801755444581311801812754366464 : Int) = (993984567449644277335996354130856351035938830267154481141604621355771103141702398580443734606246007302981430163205939827485952045888868387524744253853 : Int) * 1 * 2945018247517323568681600654778185372393851272663023083742977339503482039679480125272393212615343151440398145909109303963527752373603510889162623603625508732928 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G004082P04LogY) * q11EdgeS000G004082P04LogP6) / ((1 : Rat) - (q11EdgeS000G004082P04LogY ^ 2)))) = N3.frac (993984567449644277335996354130856351035938830267154481141604621355771103141702398580443734606246007302981430163205939827485952045888868387524744253853) (1472509123758661784340800327389092686196925636331511541871488669751741019839740062636196606307671575720199072954554651981763876186801755444581311801812754366464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G004082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G004082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G004082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G004082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((188540305141 : Int) * 1099511627776 - (754161220563 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G004082P04LogUp - q11EdgeS000G004082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (754161220563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (754161220563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (754161220563 : Int) = (1 : Int) * 1099511627776 * (754161220563 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G004082P04LogUp - q11EdgeS000G004082P04LogDown) / q11EdgeS000G004082P04LogDown) = N3.frac (1) (754161220563) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (439510418248937049684369690025467968819441222249856619841904017528210666592443288661597673245022770036130017770153423703351091795722200805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1472509123758661784340800327389092686196925636331511541871488669751741019839740062636196606307671575720199072954554651981763876186801755444581311801812754366464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (242964005420179194416232054019200293222492729994699404408795630509037268273557110334972440040765809993832847037501517576991039570822289648355916447299104470466560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-165702116972488920249578822712599412294193944224933044026038743325782819226257878564032488483831953952912783721993218492587763984522421384 : Int) * 1472509123758661784340800327389092686196925636331511541871488669751741019839740062636196606307671575720199072954554651981763876186801755444581311801812754366464 - (993984567449644277335996354130856351035938830267154481141604621355771103141702398580443734606246007302981430163205939827485952045888868387524744253853 : Int) * 439510418248937049684369690025467968819441222249856619841904017528210666592443288661597673245022770036130017770153423703351091795722200805) * (242964005420179194416232054019200293222492729994699404408795630509037268273557110334972440040765809993832847037501517576991039570822289648355916447299104470466560 : Int) = (-91601128088661222294133574488793737278471558575220666623117838479358049938136222651145860644090887640681304273086667433883527024795602020229254014066863321537073 : Int) * 439510418248937049684369690025467968819441222249856619841904017528210666592443288661597673245022770036130017770153423703351091795722200805 * 1472509123758661784340800327389092686196925636331511541871488669751741019839740062636196606307671575720199072954554651981763876186801755444581311801812754366464 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082P04LogY) * q11EdgeS000G004082P04LogP6) / ((1 : Rat) - (q11EdgeS000G004082P04LogY ^ 2))))) = N3.frac (-91601128088661222294133574488793737278471558575220666623117838479358049938136222651145860644090887640681304273086667433883527024795602020229254014066863321537073) (242964005420179194416232054019200293222492729994699404408795630509037268273557110334972440040765809993832847037501517576991039570822289648355916447299104470466560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G004082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (242964005420179194416232054019200293222492729994699404408795630509037268273557110334972440040765809993832847037501517576991039570822289648355916447299104470466560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (23170853178041381303427892114563016245126030921430530968551219035056807353358946832177394870831089972861561492681648023318389851648549046359626431207571456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-91601128088661222294133574488793737278471558575220666623117838479358049938136222651145860644090887640681304273086667433883527024795602020229254014066863321537073 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 242964005420179194416232054019200293222492729994699404408795630509037268273557110334972440040765809993832847037501517576991039570822289648355916447299104470466560) * (23170853178041381303427892114563016245126030921430530968551219035056807353358946832177394870831089972861561492681648023318389851648549046359626431207571456000000000000000000000 : Int) = (23385858781856130170710012691040484740860507149902876572226015856851731363554372152382554133542444967669390630627357832615247252205160353299531169318506427743196349136964011679 : Int) * 242964005420179194416232054019200293222492729994699404408795630509037268273557110334972440040765809993832847037501517576991039570822289648355916447299104470466560 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082P04LogY) * q11EdgeS000G004082P04LogP6) / ((1 : Rat) - (q11EdgeS000G004082P04LogY ^ 2))))) + ((q11EdgeS000G004082P04LogK : Rat) * L2.lo)) = N3.frac (23385858781856130170710012691040484740860507149902876572226015856851731363554372152382554133542444967669390630627357832615247252205160353299531169318506427743196349136964011679) (23170853178041381303427892114563016245126030921430530968551219035056807353358946832177394870831089972861561492681648023318389851648549046359626431207571456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (439510418248937049684369690025467968819441222249856619841904017528210666592443288661597673245022770036130017770153423703351091795722200805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1472509123758661784340800327389092686196925636331511541871488669751741019839740062636196606307671575720199072954554651981763876186801755444581311801812754366464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (242964005420179194416232054019200293222492729994699404408795630509037268273557110334972440040765809993832847037501517576991039570822289648355916447299104470466560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-165702116972488920249578822712599412294193944224933044026038743325782819226257878564032488483831953952912783721993218492587763984522421384 : Int) * 1472509123758661784340800327389092686196925636331511541871488669751741019839740062636196606307671575720199072954554651981763876186801755444581311801812754366464 + (993984567449644277335996354130856351035938830267154481141604621355771103141702398580443734606246007302981430163205939827485952045888868387524744253853 : Int) * 439510418248937049684369690025467968819441222249856619841904017528210666592443288661597673245022770036130017770153423703351091795722200805) * (242964005420179194416232054019200293222492729994699404408795630509037268273557110334972440040765809993832847037501517576991039570822289648355916447299104470466560 : Int) = (-91601127760646315035750962967914940415288962733360852634956859702628524890731758614384069112544455220620121863102795480025566881725237845085927446183697717765583 : Int) * 439510418248937049684369690025467968819441222249856619841904017528210666592443288661597673245022770036130017770153423703351091795722200805 * 1472509123758661784340800327389092686196925636331511541871488669751741019839740062636196606307671575720199072954554651981763876186801755444581311801812754366464 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082P04LogY) * q11EdgeS000G004082P04LogP6) / ((1 : Rat) - (q11EdgeS000G004082P04LogY ^ 2))))) = N3.frac (-91601127760646315035750962967914940415288962733360852634956859702628524890731758614384069112544455220620121863102795480025566881725237845085927446183697717765583) (242964005420179194416232054019200293222492729994699404408795630509037268273557110334972440040765809993832847037501517576991039570822289648355916447299104470466560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (242964005420179194416232054019200293222492729994699404408795630509037268273557110334972440040765809993832847037501517576991039570822289648355916447299104470466560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (754161220563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (242964005420179194416232054019200293222492729994699404408795630509037268273557110334972440040765809993832847037501517576991039570822289648355916447299104470466560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-91601127760646315035750962967914940415288962733360852634956859702628524890731758614384069112544455220620121863102795480025566881725237845085927446183697717765583 : Int) * 754161220563 + (1 : Int) * 242964005420179194416232054019200293222492729994699404408795630509037268273557110334972440040765809993832847037501517576991039570822289648355916447299104470466560) * (242964005420179194416232054019200293222492729994699404408795630509037268273557110334972440040765809993832847037501517576991039570822289648355916447299104470466560 : Int) = (-91601127760324150492155363400528129545352656841832311147416396475251870820006693983700266883546268619199822429787722257245542083908350524361699902263293259392463 : Int) * 242964005420179194416232054019200293222492729994699404408795630509037268273557110334972440040765809993832847037501517576991039570822289648355916447299104470466560 * 754161220563 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082P04LogY) * q11EdgeS000G004082P04LogP6) / ((1 : Rat) - (q11EdgeS000G004082P04LogY ^ 2))))) + ((q11EdgeS000G004082P04LogUp - q11EdgeS000G004082P04LogDown) / q11EdgeS000G004082P04LogDown)) = N3.frac (-91601127760324150492155363400528129545352656841832311147416396475251870820006693983700266883546268619199822429787722257245542083908350524361699902263293259392463) (242964005420179194416232054019200293222492729994699404408795630509037268273557110334972440040765809993832847037501517576991039570822289648355916447299104470466560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G004082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (242964005420179194416232054019200293222492729994699404408795630509037268273557110334972440040765809993832847037501517576991039570822289648355916447299104470466560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (23170853178041381303427892114563016245126030921430530968551219035056807353358946832177394870831089972861561492681648023318389851648549046359626431207571456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-91601127760324150492155363400528129545352656841832311147416396475251870820006693983700266883546268619199822429787722257245542083908350524361699902263293259392463 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 242964005420179194416232054019200293222492729994699404408795630509037268273557110334972440040765809993832847037501517576991039570822289648355916447299104470466560) * (23170853178041381303427892114563016245126030921430530968551219035056807353358946832177394870831089972861561492681648023318389851648549046359626431207571456000000000000000000000 : Int) = (23385858813168793420914493730002464237048801164015993414700612592242926463093854262259536660044265841135064718474159284930162969803336787913859190458148632165319479257679935841 : Int) * 242964005420179194416232054019200293222492729994699404408795630509037268273557110334972440040765809993832847037501517576991039570822289648355916447299104470466560 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082P04LogY) * q11EdgeS000G004082P04LogP6) / ((1 : Rat) - (q11EdgeS000G004082P04LogY ^ 2))))) + ((q11EdgeS000G004082P04LogUp - q11EdgeS000G004082P04LogDown) / q11EdgeS000G004082P04LogDown)) + ((q11EdgeS000G004082P04LogK : Rat) * L2.hi)) = N3.frac (23385858813168793420914493730002464237048801164015993414700612592242926463093854262259536660044265841135064718474159284930162969803336787913859190458148632165319479257679935841) (23170853178041381303427892114563016245126030921430530968551219035056807353358946832177394870831089972861561492681648023318389851648549046359626431207571456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (23170853178041381303427892114563016245126030921430530968551219035056807353358946832177394870831089972861561492681648023318389851648549046359626431207571456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1109714150730 : Int) * 23170853178041381303427892114563016245126030921430530968551219035056807353358946832177394870831089972861561492681648023318389851648549046359626431207571456000000000000000000000 ≤ (23385858781856130170710012691040484740860507149902876572226015856851731363554372152382554133542444967669390630627357832615247252205160353299531169318506427743196349136964011679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18585240711927075881180111012398849551597229774261556547959484787597069630865226247509889074784925578203224163263618775586770145742525207468744328211181068763713251908364795904 rfl
  have hInt115 : (23385858781856130170710012691040484740860507149902876572226015856851731363554372152382554133542444967669390630627357832615247252205160353299531169318506427743196349136964011679 : Int) * 1099511627776 < ((1109714150730 : Int)+1) * 23170853178041381303427892114563016245126030921430530968551219035056807353358946832177394870831089972861561492681648023318389851648549046359626431207571456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4585612466114305422247781102164166693528801147168974420591734247459737722493720584667505796046164394658337329418029247731619705906023838890882102996390387236286748091635204095 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082P04LogY) * q11EdgeS000G004082P04LogP6) / ((1 : Rat) - (q11EdgeS000G004082P04LogY ^ 2))))) + ((q11EdgeS000G004082P04LogK : Rat) * L2.lo))) = N3.frac (1109714150730) 1099511627776 := root129_rdn_cert (1109714150730 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (23170853178041381303427892114563016245126030921430530968551219035056807353358946832177394870831089972861561492681648023318389851648549046359626431207571456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1109714152217 : Int)-1) * 23170853178041381303427892114563016245126030921430530968551219035056807353358946832177394870831089972861561492681648023318389851648549046359626431207571456000000000000000000000 < (23385858813168793420914493730002464237048801164015993414700612592242926463093854262259536660044265841135064718474159284930162969803336787913859190458148632165319479257679935841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15334758376498170985746182000884248148305496990617769739996470725831665150342178461027238632002668695463529788188480145077551308042475612720806340157545677692334405753153519615 rfl
  have hInt119 : (23385858813168793420914493730002464237048801164015993414700612592242926463093854262259536660044265841135064718474159284930162969803336787913859190458148632165319479257679935841 : Int) * 1099511627776 ≤ (1109714152217 : Int) * 23170853178041381303427892114563016245126030921430530968551219035056807353358946832177394870831089972861561492681648023318389851648549046359626431207571456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7836094801543210317681710113678768096820533930812761228554748309225142203016768371150156238828421277398031704493167878240838543606073433638820091050025778307665594246846480384 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082P04LogY) * q11EdgeS000G004082P04LogP6) / ((1 : Rat) - (q11EdgeS000G004082P04LogY ^ 2))))) + ((q11EdgeS000G004082P04LogUp - q11EdgeS000G004082P04LogDown) / q11EdgeS000G004082P04LogDown)) + ((q11EdgeS000G004082P04LogK : Rat) * L2.hi))) = N3.frac (1109714152217) 1099511627776 := root129_rup_cert (1109714152217 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G004082P04LogPositive.lo = N3.frac (554857075365) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G004082P04LogPositive.hi = N3.frac (1109714152217) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1109714150730 : Int) * 549755813888 = (554857075365 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082P04LogY) * q11EdgeS000G004082P04LogP6) / ((1 : Rat) - (q11EdgeS000G004082P04LogY ^ 2))))) + ((q11EdgeS000G004082P04LogK : Rat) * L2.lo))) = q11EdgeS000G004082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1109714152217 : Int) * 1099511627776 = (1109714152217 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G004082P04LogY * q11EdgeS000G004082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082P04LogY) * q11EdgeS000G004082P04LogP6) / ((1 : Rat) - (q11EdgeS000G004082P04LogY ^ 2))))) + ((q11EdgeS000G004082P04LogUp - q11EdgeS000G004082P04LogDown) / q11EdgeS000G004082P04LogDown)) + ((q11EdgeS000G004082P04LogK : Rat) * L2.hi))) = q11EdgeS000G004082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G004082P04LogValue : QI := ⟨((554857075365 : Rat) / 549755813888), ((1109714152217 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G004082P04LogValue_exact : logI q11EdgeS000G004082P04LogArgument = q11EdgeS000G004082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G004082P04LogArgument q11EdgeS000G004082P04LogK q11EdgeS000G004082P04LogPositive q11EdgeS000G004082P04LogValue q11EdgeS000G004082P04LogK_exact q11EdgeS000G004082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P04LogArgument = N3.frac (6859219763837112669811874264169458867881) (2500059563580582286823785467222025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2500059563580582286823785467222025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500059563580582286823785467222024999999 rfl
  have hInt7 : (0 : Int) * 2500059563580582286823785467222025000000 < (6859219763837112669811874264169458867881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6859219763837112669811874264169458867880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G004082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G004082P04LogPositive.lo = N3.frac (554857075365) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G004082P04LogPositive.hi = N3.frac (1109714152217) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G004082P04LogValue.lo = N3.frac (554857075365) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G004082P04LogValue.hi = N3.frac (1109714152217) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (554857075365 : Int) * 549755813888 = (554857075365 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G004082P04LogPositive.lo = q11EdgeS000G004082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1109714152217 : Int) * 1099511627776 = (1109714152217 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G004082P04LogPositive.hi = q11EdgeS000G004082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G004082P04AtanMagnitude : Rat := ((82819463811841307891 : Rat) / 395193315000000000)
def q11EdgeS000G004082P04AtanReduced : Rat := ((395193315000000000 : Rat) / 82819463811841307891)
def q11EdgeS000G004082P04AtanRatio : Rat := ((395193315000000000 : Rat) / 82819463811841307891)
def q11EdgeS000G004082P04AtanDown : Rat := ((5246588483 : Rat) / 1099511627776)
def q11EdgeS000G004082P04AtanUp : Rat := ((1311647121 : Rat) / 274877906944)
def q11EdgeS000G004082P04AtanIndex : Nat := 0
theorem q11EdgeS000G004082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G004082P04AtanArgument = q11EdgeS000G004082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G004082P04AtanArgument = N3.frac (82819463811841307891) (395193315000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (395193315000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395193314999999999 rfl
  have hInt5 : (0 : Int) * 395193315000000000 ≤ (82819463811841307891 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82819463811841307891 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G004082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G004082P04AtanMagnitude = N3.frac (82819463811841307891) (395193315000000000) := rfl
  have hInt8 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (82819463811841307891 : Int) * 395193315000000000 = (82819463811841307891 : Int) * 395193315000000000 := rfl
  have hBridge11 : q11EdgeS000G004082P04AtanArgument = q11EdgeS000G004082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G004082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G004082P04AtanMagnitude = q11EdgeS000G004082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G004082P04AtanMagnitude = N3.frac (82819463811841307891) (395193315000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (395193315000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395193314999999999 rfl
  have hInt5 : (1 : Int) * 395193315000000000 < (82819463811841307891 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82424270496841307890 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G004082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82819463811841307891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (82819463811841307891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 395193315000000000 * (82819463811841307891 : Int) = (395193315000000000 : Int) * 1 * (82819463811841307891 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G004082P04AtanMagnitude) = N3.frac (395193315000000000) (82819463811841307891) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G004082P04AtanReduced = N3.frac (395193315000000000) (82819463811841307891) := rfl
  have hInt14 : (82819463811841307891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (82819463811841307891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (395193315000000000 : Int) * 82819463811841307891 = (395193315000000000 : Int) * 82819463811841307891 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G004082P04AtanMagnitude) = q11EdgeS000G004082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G004082P04AtanIndex_exact : atIdx q11EdgeS000G004082P04AtanReduced = q11EdgeS000G004082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G004082P04AtanReduced = N3.frac (395193315000000000) (82819463811841307891) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (82819463811841307891 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82819463811841307890 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (395193315000000000 : Int) * 8 < (1 : Int) * 82819463811841307891 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79657917291841307890 rfl
  have hBridge13 : q11EdgeS000G004082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G004082P04AtanIndex]
theorem q11EdgeS000G004082P04AtanRatio_exact : (q11EdgeS000G004082P04AtanReduced - (q11EdgeS000G004082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G004082P04AtanReduced * ((q11EdgeS000G004082P04AtanIndex : Rat) / 4)) = q11EdgeS000G004082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G004082P04AtanReduced = N3.frac (395193315000000000) (82819463811841307891) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G004082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G004082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G004082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G004082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (82819463811841307891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82819463811841307891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((395193315000000000 : Int) * 1 - (0 : Int) * 82819463811841307891) * (82819463811841307891 : Int) = (395193315000000000 : Int) * 82819463811841307891 * 1 := rfl
  have hBridge16 : (q11EdgeS000G004082P04AtanReduced - ((q11EdgeS000G004082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (395193315000000000) (82819463811841307891) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (82819463811841307891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (395193315000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 82819463811841307891 * 1 := rfl
  have hBridge22 : (q11EdgeS000G004082P04AtanReduced * ((q11EdgeS000G004082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G004082P04AtanReduced * ((q11EdgeS000G004082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (82819463811841307891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82819463811841307891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (395193315000000000 : Int) * 1 * (82819463811841307891 : Int) = (395193315000000000 : Int) * 82819463811841307891 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G004082P04AtanReduced - ((q11EdgeS000G004082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G004082P04AtanReduced * ((q11EdgeS000G004082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (395193315000000000) (82819463811841307891) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G004082P04AtanRatio = N3.frac (395193315000000000) (82819463811841307891) := rfl
  have hInt35 : (82819463811841307891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (82819463811841307891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (395193315000000000 : Int) * 82819463811841307891 = (395193315000000000 : Int) * 82819463811841307891 := rfl
  have hBridge38 : ((q11EdgeS000G004082P04AtanReduced - ((q11EdgeS000G004082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G004082P04AtanReduced * ((q11EdgeS000G004082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G004082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G004082P04AtanDown_exact : rdn q11EdgeS000G004082P04AtanRatio = q11EdgeS000G004082P04AtanDown := by
  have hBridge1 : q11EdgeS000G004082P04AtanRatio = N3.frac (395193315000000000) (82819463811841307891) := rfl
  have hInt2 : 0 < (82819463811841307891 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (5246588483 : Int) * 82819463811841307891 ≤ (395193315000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58401632435422380647 rfl
  have hInt4 : (395193315000000000 : Int) * 1099511627776 < ((5246588483 : Int)+1) * 82819463811841307891 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24417831376418927243 rfl
  have hBridge5 : (rdn q11EdgeS000G004082P04AtanRatio) = N3.frac (5246588483) 1099511627776 := root129_rdn_cert (5246588483 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G004082P04AtanDown = N3.frac (5246588483) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5246588483 : Int) * 1099511627776 = (5246588483 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G004082P04AtanRatio) = q11EdgeS000G004082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G004082P04AtanUp_exact : rup q11EdgeS000G004082P04AtanRatio = q11EdgeS000G004082P04AtanUp := by
  have hBridge1 : q11EdgeS000G004082P04AtanRatio = N3.frac (395193315000000000) (82819463811841307891) := rfl
  have hInt2 : 0 < (82819463811841307891 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((5246588484 : Int)-1) * 82819463811841307891 < (395193315000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58401632435422380646 rfl
  have hInt4 : (395193315000000000 : Int) * 1099511627776 ≤ (5246588484 : Int) * 82819463811841307891 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24417831376418927244 rfl
  have hBridge5 : (rup q11EdgeS000G004082P04AtanRatio) = N3.frac (5246588484) 1099511627776 := root129_rup_cert (5246588484 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G004082P04AtanUp = N3.frac (1311647121) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5246588484 : Int) * 274877906944 = (1311647121 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G004082P04AtanRatio) = q11EdgeS000G004082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G004082P04AtanH0 : Rat := ((8947427918362947423902581885077485005078673343736333008672281617533969404348080454405417725446362682636010148332782864324493 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G004082P04AtanH1 : Rat := ((2467031322668097996706260764473517494614500312581180664965635397611610844511913206996949157301783323 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G004082P04AtanH2 : Rat := ((1224405102243829934729561109684243908883725269096022994711301471166614546813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G004082P04AtanH3 : Rat := ((144686099758506826294586714755085271158181137223919 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G004082P04AtanH4 : Rat := ((13297936275544531387596335 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G004082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G004082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G004082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G004082P04AtanP1 : Rat := ((27526690709948241289 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G004082P04AtanP2 : Rat := ((757718701441150812041512129344164381521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G004082P04AtanP3 : Rat := ((20857488339714171126244860256782456127221287146150360820569 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G004082P04AtanP4 : Rat := ((574137630513663841684993496409693997330898594063620523628259057925732446273441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G004082P04AtanP5 : Rat := ((15804108980092166375281239715698218778853662235956839465022888852981467466768392249283119940305449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G004082P04AtanP6 : Rat := ((435034819841312610796915379726611100793252102451001501247844420664384002007134147387009294502256472588510183013483761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G004082P04AtanH6_exact : hsum (-q11EdgeS000G004082P04AtanDown ^ 2) 6 0 = q11EdgeS000G004082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G004082P04AtanDown = N3.frac (5246588483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5246588483 : Int) * (5246588483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27526690709948241289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanDown) = N3.frac (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P04AtanDown ^ 2) = (q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanDown) := pow_two q11EdgeS000G004082P04AtanDown
  have hBridge8 : (q11EdgeS000G004082P04AtanDown ^ 2) = N3.frac (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P04AtanDown ^ 2)) = N3.frac (-27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G004082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G004082P04AtanH5_exact : hsum (-q11EdgeS000G004082P04AtanDown ^ 2) 5 1 = q11EdgeS000G004082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G004082P04AtanDown = N3.frac (5246588483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5246588483 : Int) * (5246588483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27526690709948241289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanDown) = N3.frac (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P04AtanDown ^ 2) = (q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanDown) := pow_two q11EdgeS000G004082P04AtanDown
  have hBridge8 : (q11EdgeS000G004082P04AtanDown ^ 2) = N3.frac (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P04AtanDown ^ 2)) = N3.frac (-27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-27526690709948241289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P04AtanDown ^ 2)) * q11EdgeS000G004082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G004082P04AtanDown ^ 2)) * q11EdgeS000G004082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G004082P04AtanDown ^ 2)) * q11EdgeS000G004082P04AtanH6)) = q11EdgeS000G004082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P04AtanDown ^ 2) 5 0 q11EdgeS000G004082P04AtanH6 q11EdgeS000G004082P04AtanH5 q11EdgeS000G004082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6768bb0cdea05bd0 : q11EdgeS000G004082P04AtanH4 = N3.frac (13297936275544531387596335) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G004082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P04AtanH4_exact : hsum (-q11EdgeS000G004082P04AtanDown ^ 2) 4 2 = q11EdgeS000G004082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G004082P04AtanDown = N3.frac (5246588483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5246588483 : Int) * (5246588483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27526690709948241289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanDown) = N3.frac (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P04AtanDown ^ 2) = (q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanDown) := pow_two q11EdgeS000G004082P04AtanDown
  have hBridge8 : (q11EdgeS000G004082P04AtanDown ^ 2) = N3.frac (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P04AtanDown ^ 2)) = N3.frac (-27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P04AtanH4 = N3.frac (13297936275544531387596335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6768bb0cdea05bd0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-27526690709948241289 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-27526690709948241289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P04AtanDown ^ 2)) * q11EdgeS000G004082P04AtanH5) = N3.frac (-27526690709948241289) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-27526690709948241289 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297936275544531387596335 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G004082P04AtanDown ^ 2)) * q11EdgeS000G004082P04AtanH5)) = N3.frac (13297936275544531387596335) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297936275544531387596335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297936275544531387596335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G004082P04AtanDown ^ 2)) * q11EdgeS000G004082P04AtanH5)) = q11EdgeS000G004082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P04AtanDown ^ 2) 4 1 q11EdgeS000G004082P04AtanH5 q11EdgeS000G004082P04AtanH4 q11EdgeS000G004082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7beff3afaa356700 : q11EdgeS000G004082P04AtanH3 = N3.frac (144686099758506826294586714755085271158181137223919) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G004082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P04AtanH3_exact : hsum (-q11EdgeS000G004082P04AtanDown ^ 2) 3 3 = q11EdgeS000G004082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G004082P04AtanDown = N3.frac (5246588483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5246588483 : Int) * (5246588483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27526690709948241289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanDown) = N3.frac (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P04AtanDown ^ 2) = (q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanDown) := pow_two q11EdgeS000G004082P04AtanDown
  have hBridge8 : (q11EdgeS000G004082P04AtanDown ^ 2) = N3.frac (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P04AtanDown ^ 2)) = N3.frac (-27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P04AtanH3 = N3.frac (144686099758506826294586714755085271158181137223919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7beff3afaa356700
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P04AtanH4 = N3.frac (13297936275544531387596335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6768bb0cdea05bd0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-27526690709948241289 : Int) * (13297936275544531387596335 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-366048178937515368297669118106826822312075815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P04AtanDown ^ 2)) * q11EdgeS000G004082P04AtanH4) = N3.frac (-366048178937515368297669118106826822312075815) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-366048178937515368297669118106826822312075815 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144686099758506826294586714755085271158181137223919 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G004082P04AtanDown ^ 2)) * q11EdgeS000G004082P04AtanH4)) = N3.frac (144686099758506826294586714755085271158181137223919) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144686099758506826294586714755085271158181137223919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144686099758506826294586714755085271158181137223919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G004082P04AtanDown ^ 2)) * q11EdgeS000G004082P04AtanH4)) = q11EdgeS000G004082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P04AtanDown ^ 2) 3 2 q11EdgeS000G004082P04AtanH4 q11EdgeS000G004082P04AtanH3 q11EdgeS000G004082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_073da21bb1f70e2f : q11EdgeS000G004082P04AtanH2 = N3.frac (1224405102243829934729561109684243908883725269096022994711301471166614546813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G004082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P04AtanH2_exact : hsum (-q11EdgeS000G004082P04AtanDown ^ 2) 2 4 = q11EdgeS000G004082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G004082P04AtanDown = N3.frac (5246588483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5246588483 : Int) * (5246588483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27526690709948241289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanDown) = N3.frac (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P04AtanDown ^ 2) = (q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanDown) := pow_two q11EdgeS000G004082P04AtanDown
  have hBridge8 : (q11EdgeS000G004082P04AtanDown ^ 2) = N3.frac (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P04AtanDown ^ 2)) = N3.frac (-27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P04AtanH2 = N3.frac (1224405102243829934729561109684243908883725269096022994711301471166614546813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_073da21bb1f70e2f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P04AtanH3 = N3.frac (144686099758506826294586714755085271158181137223919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7beff3afaa356700
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-27526690709948241289 : Int) * (144686099758506826294586714755085271158181137223919 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-3982729518081134332811666119724516944214287756188653394325265834191591 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P04AtanDown ^ 2)) * q11EdgeS000G004082P04AtanH3) = N3.frac (-3982729518081134332811666119724516944214287756188653394325265834191591) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-3982729518081134332811666119724516944214287756188653394325265834191591 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224405102243829934729561109684243908883725269096022994711301471166614546813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G004082P04AtanDown ^ 2)) * q11EdgeS000G004082P04AtanH3)) = N3.frac (1224405102243829934729561109684243908883725269096022994711301471166614546813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224405102243829934729561109684243908883725269096022994711301471166614546813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224405102243829934729561109684243908883725269096022994711301471166614546813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G004082P04AtanDown ^ 2)) * q11EdgeS000G004082P04AtanH3)) = q11EdgeS000G004082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P04AtanDown ^ 2) 2 3 q11EdgeS000G004082P04AtanH3 q11EdgeS000G004082P04AtanH2 q11EdgeS000G004082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e29f553237c062bd : q11EdgeS000G004082P04AtanH1 = N3.frac (2467031322668097996706260764473517494614500312581180664965635397611610844511913206996949157301783323) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G004082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P04AtanH1_exact : hsum (-q11EdgeS000G004082P04AtanDown ^ 2) 1 5 = q11EdgeS000G004082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G004082P04AtanDown = N3.frac (5246588483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5246588483 : Int) * (5246588483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27526690709948241289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanDown) = N3.frac (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P04AtanDown ^ 2) = (q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanDown) := pow_two q11EdgeS000G004082P04AtanDown
  have hBridge8 : (q11EdgeS000G004082P04AtanDown ^ 2) = N3.frac (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P04AtanDown ^ 2)) = N3.frac (-27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P04AtanH1 = N3.frac (2467031322668097996706260764473517494614500312581180664965635397611610844511913206996949157301783323) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e29f553237c062bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P04AtanH2 = N3.frac (1224405102243829934729561109684243908883725269096022994711301471166614546813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_073da21bb1f70e2f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-27526690709948241289 : Int) * (1224405102243829934729561109684243908883725269096022994711301471166614546813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-33703820553148459989306152315197751623410740753284323197659423052938764726628279572053109961957 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P04AtanDown ^ 2)) * q11EdgeS000G004082P04AtanH2) = N3.frac (-33703820553148459989306152315197751623410740753284323197659423052938764726628279572053109961957) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-33703820553148459989306152315197751623410740753284323197659423052938764726628279572053109961957 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467031322668097996706260764473517494614500312581180664965635397611610844511913206996949157301783323 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G004082P04AtanDown ^ 2)) * q11EdgeS000G004082P04AtanH2)) = N3.frac (2467031322668097996706260764473517494614500312581180664965635397611610844511913206996949157301783323) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467031322668097996706260764473517494614500312581180664965635397611610844511913206996949157301783323 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467031322668097996706260764473517494614500312581180664965635397611610844511913206996949157301783323 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G004082P04AtanDown ^ 2)) * q11EdgeS000G004082P04AtanH2)) = q11EdgeS000G004082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P04AtanDown ^ 2) 1 4 q11EdgeS000G004082P04AtanH2 q11EdgeS000G004082P04AtanH1 q11EdgeS000G004082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_44510614a0dea8f4 : q11EdgeS000G004082P04AtanH0 = N3.frac (8947427918362947423902581885077485005078673343736333008672281617533969404348080454405417725446362682636010148332782864324493) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G004082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P04AtanH0_exact : hsum (-q11EdgeS000G004082P04AtanDown ^ 2) 0 6 = q11EdgeS000G004082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G004082P04AtanDown = N3.frac (5246588483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5246588483 : Int) * (5246588483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27526690709948241289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanDown) = N3.frac (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P04AtanDown ^ 2) = (q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanDown) := pow_two q11EdgeS000G004082P04AtanDown
  have hBridge8 : (q11EdgeS000G004082P04AtanDown ^ 2) = N3.frac (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P04AtanDown ^ 2)) = N3.frac (-27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P04AtanH0 = N3.frac (8947427918362947423902581885077485005078673343736333008672281617533969404348080454405417725446362682636010148332782864324493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_44510614a0dea8f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P04AtanH1 = N3.frac (2467031322668097996706260764473517494614500312581180664965635397611610844511913206996949157301783323) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e29f553237c062bd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-27526690709948241289 : Int) * (2467031322668097996706260764473517494614500312581180664965635397611610844511913206996949157301783323 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-67909208190839255178045912951139473757228416926463285953052879374605940274284986303423669314903289394342552787200223347 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P04AtanDown ^ 2)) * q11EdgeS000G004082P04AtanH1) = N3.frac (-67909208190839255178045912951139473757228416926463285953052879374605940274284986303423669314903289394342552787200223347) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-67909208190839255178045912951139473757228416926463285953052879374605940274284986303423669314903289394342552787200223347 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947427918362947423902581885077485005078673343736333008672281617533969404348080454405417725446362682636010148332782864324493 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G004082P04AtanDown ^ 2)) * q11EdgeS000G004082P04AtanH1)) = N3.frac (8947427918362947423902581885077485005078673343736333008672281617533969404348080454405417725446362682636010148332782864324493) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947427918362947423902581885077485005078673343736333008672281617533969404348080454405417725446362682636010148332782864324493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947427918362947423902581885077485005078673343736333008672281617533969404348080454405417725446362682636010148332782864324493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G004082P04AtanDown ^ 2)) * q11EdgeS000G004082P04AtanH1)) = q11EdgeS000G004082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P04AtanDown ^ 2) 0 5 q11EdgeS000G004082P04AtanH1 q11EdgeS000G004082P04AtanH0 q11EdgeS000G004082P04AtanH1_exact hBridge33
theorem q11EdgeS000G004082P04AtanP0_exact : (q11EdgeS000G004082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G004082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G004082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G004082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_51ff837530f8511f : q11EdgeS000G004082P04AtanP1 = N3.frac (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G004082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P04AtanP1_exact : (q11EdgeS000G004082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G004082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G004082P04AtanP1 = N3.frac (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_51ff837530f8511f
  have hBridge2 : q11EdgeS000G004082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G004082P04AtanDown = N3.frac (5246588483) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5246588483 : Int) * (5246588483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27526690709948241289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanDown) = N3.frac (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P04AtanDown ^ 2) = (q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanDown) := pow_two q11EdgeS000G004082P04AtanDown
  have hBridge10 : (q11EdgeS000G004082P04AtanDown ^ 2) = N3.frac (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (27526690709948241289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27526690709948241289 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P04AtanP0 * (q11EdgeS000G004082P04AtanDown ^ 2)) = N3.frac (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27526690709948241289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (27526690709948241289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P04AtanP0 * (q11EdgeS000G004082P04AtanDown ^ 2)) = q11EdgeS000G004082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P04AtanDown ^ 2) 0 q11EdgeS000G004082P04AtanP0 q11EdgeS000G004082P04AtanP1 q11EdgeS000G004082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e26eb7cead47adda : q11EdgeS000G004082P04AtanP2 = N3.frac (757718701441150812041512129344164381521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G004082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P04AtanP2_exact : (q11EdgeS000G004082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G004082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G004082P04AtanP2 = N3.frac (757718701441150812041512129344164381521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e26eb7cead47adda
  have hBridge2 : q11EdgeS000G004082P04AtanP1 = N3.frac (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_51ff837530f8511f
  have hBridge3 : q11EdgeS000G004082P04AtanDown = N3.frac (5246588483) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5246588483 : Int) * (5246588483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27526690709948241289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanDown) = N3.frac (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P04AtanDown ^ 2) = (q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanDown) := pow_two q11EdgeS000G004082P04AtanDown
  have hBridge10 : (q11EdgeS000G004082P04AtanDown ^ 2) = N3.frac (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27526690709948241289 : Int) * (27526690709948241289 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (757718701441150812041512129344164381521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P04AtanP1 * (q11EdgeS000G004082P04AtanDown ^ 2)) = N3.frac (757718701441150812041512129344164381521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (757718701441150812041512129344164381521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (757718701441150812041512129344164381521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P04AtanP1 * (q11EdgeS000G004082P04AtanDown ^ 2)) = q11EdgeS000G004082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P04AtanDown ^ 2) 1 q11EdgeS000G004082P04AtanP1 q11EdgeS000G004082P04AtanP2 q11EdgeS000G004082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_08b81f66e4908978 : q11EdgeS000G004082P04AtanP3 = N3.frac (20857488339714171126244860256782456127221287146150360820569) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G004082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P04AtanP3_exact : (q11EdgeS000G004082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G004082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G004082P04AtanP3 = N3.frac (20857488339714171126244860256782456127221287146150360820569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_08b81f66e4908978
  have hBridge2 : q11EdgeS000G004082P04AtanP2 = N3.frac (757718701441150812041512129344164381521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e26eb7cead47adda
  have hBridge3 : q11EdgeS000G004082P04AtanDown = N3.frac (5246588483) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5246588483 : Int) * (5246588483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27526690709948241289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanDown) = N3.frac (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P04AtanDown ^ 2) = (q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanDown) := pow_two q11EdgeS000G004082P04AtanDown
  have hBridge10 : (q11EdgeS000G004082P04AtanDown ^ 2) = N3.frac (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (757718701441150812041512129344164381521 : Int) * (27526690709948241289 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (20857488339714171126244860256782456127221287146150360820569 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P04AtanP2 * (q11EdgeS000G004082P04AtanDown ^ 2)) = N3.frac (20857488339714171126244860256782456127221287146150360820569) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20857488339714171126244860256782456127221287146150360820569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (20857488339714171126244860256782456127221287146150360820569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P04AtanP2 * (q11EdgeS000G004082P04AtanDown ^ 2)) = q11EdgeS000G004082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P04AtanDown ^ 2) 2 q11EdgeS000G004082P04AtanP2 q11EdgeS000G004082P04AtanP3 q11EdgeS000G004082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a64415e9a221521b : q11EdgeS000G004082P04AtanP4 = N3.frac (574137630513663841684993496409693997330898594063620523628259057925732446273441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G004082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P04AtanP4_exact : (q11EdgeS000G004082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G004082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G004082P04AtanP4 = N3.frac (574137630513663841684993496409693997330898594063620523628259057925732446273441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a64415e9a221521b
  have hBridge2 : q11EdgeS000G004082P04AtanP3 = N3.frac (20857488339714171126244860256782456127221287146150360820569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_08b81f66e4908978
  have hBridge3 : q11EdgeS000G004082P04AtanDown = N3.frac (5246588483) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5246588483 : Int) * (5246588483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27526690709948241289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanDown) = N3.frac (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P04AtanDown ^ 2) = (q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanDown) := pow_two q11EdgeS000G004082P04AtanDown
  have hBridge10 : (q11EdgeS000G004082P04AtanDown ^ 2) = N3.frac (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20857488339714171126244860256782456127221287146150360820569 : Int) * (27526690709948241289 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (574137630513663841684993496409693997330898594063620523628259057925732446273441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P04AtanP3 * (q11EdgeS000G004082P04AtanDown ^ 2)) = N3.frac (574137630513663841684993496409693997330898594063620523628259057925732446273441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (574137630513663841684993496409693997330898594063620523628259057925732446273441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (574137630513663841684993496409693997330898594063620523628259057925732446273441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P04AtanP3 * (q11EdgeS000G004082P04AtanDown ^ 2)) = q11EdgeS000G004082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P04AtanDown ^ 2) 3 q11EdgeS000G004082P04AtanP3 q11EdgeS000G004082P04AtanP4 q11EdgeS000G004082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d6006740974141b9 : q11EdgeS000G004082P04AtanP5 = N3.frac (15804108980092166375281239715698218778853662235956839465022888852981467466768392249283119940305449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G004082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P04AtanP5_exact : (q11EdgeS000G004082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G004082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G004082P04AtanP5 = N3.frac (15804108980092166375281239715698218778853662235956839465022888852981467466768392249283119940305449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d6006740974141b9
  have hBridge2 : q11EdgeS000G004082P04AtanP4 = N3.frac (574137630513663841684993496409693997330898594063620523628259057925732446273441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a64415e9a221521b
  have hBridge3 : q11EdgeS000G004082P04AtanDown = N3.frac (5246588483) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5246588483 : Int) * (5246588483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27526690709948241289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanDown) = N3.frac (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P04AtanDown ^ 2) = (q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanDown) := pow_two q11EdgeS000G004082P04AtanDown
  have hBridge10 : (q11EdgeS000G004082P04AtanDown ^ 2) = N3.frac (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (574137630513663841684993496409693997330898594063620523628259057925732446273441 : Int) * (27526690709948241289 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (15804108980092166375281239715698218778853662235956839465022888852981467466768392249283119940305449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P04AtanP4 * (q11EdgeS000G004082P04AtanDown ^ 2)) = N3.frac (15804108980092166375281239715698218778853662235956839465022888852981467466768392249283119940305449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15804108980092166375281239715698218778853662235956839465022888852981467466768392249283119940305449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (15804108980092166375281239715698218778853662235956839465022888852981467466768392249283119940305449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P04AtanP4 * (q11EdgeS000G004082P04AtanDown ^ 2)) = q11EdgeS000G004082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P04AtanDown ^ 2) 4 q11EdgeS000G004082P04AtanP4 q11EdgeS000G004082P04AtanP5 q11EdgeS000G004082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_649daa0178078a3e : q11EdgeS000G004082P04AtanP6 = N3.frac (435034819841312610796915379726611100793252102451001501247844420664384002007134147387009294502256472588510183013483761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G004082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P04AtanP6_exact : (q11EdgeS000G004082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G004082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G004082P04AtanP6 = N3.frac (435034819841312610796915379726611100793252102451001501247844420664384002007134147387009294502256472588510183013483761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_649daa0178078a3e
  have hBridge2 : q11EdgeS000G004082P04AtanP5 = N3.frac (15804108980092166375281239715698218778853662235956839465022888852981467466768392249283119940305449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d6006740974141b9
  have hBridge3 : q11EdgeS000G004082P04AtanDown = N3.frac (5246588483) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5246588483 : Int) * (5246588483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27526690709948241289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanDown) = N3.frac (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P04AtanDown ^ 2) = (q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanDown) := pow_two q11EdgeS000G004082P04AtanDown
  have hBridge10 : (q11EdgeS000G004082P04AtanDown ^ 2) = N3.frac (27526690709948241289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15804108980092166375281239715698218778853662235956839465022888852981467466768392249283119940305449 : Int) * (27526690709948241289 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (435034819841312610796915379726611100793252102451001501247844420664384002007134147387009294502256472588510183013483761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P04AtanP5 * (q11EdgeS000G004082P04AtanDown ^ 2)) = N3.frac (435034819841312610796915379726611100793252102451001501247844420664384002007134147387009294502256472588510183013483761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (435034819841312610796915379726611100793252102451001501247844420664384002007134147387009294502256472588510183013483761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (435034819841312610796915379726611100793252102451001501247844420664384002007134147387009294502256472588510183013483761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P04AtanP5 * (q11EdgeS000G004082P04AtanDown ^ 2)) = q11EdgeS000G004082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P04AtanDown ^ 2) 5 q11EdgeS000G004082P04AtanP5 q11EdgeS000G004082P04AtanP6 q11EdgeS000G004082P04AtanP5_exact hBridge19
def q11EdgeS000G004082P04AtanSeries : QI := ⟨((737765283947950577211768280045378541845274129262338971401754579039224442258047350989190203732183840980727807614758852230797374388753268608813564070904309675477 : Rat) / (45045 * 2 ^ 520)), ((737765284088569740660752150123779958382407341180454195482668726295665040013078497563786715206115630083837950243164039376023129321382645952871594192325113874987 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G004082P04AtanShifted : QI := ⟨((737765283947950577211768280045378541845274129262338971401754579039224442258047350989190203732183840980727807614758852230797374388753268608813564070904309675477 : Rat) / (45045 * 2 ^ 520)), ((737765284088569740660752150123779958382407341180454195482668726295665040013078497563786715206115630083837950243164039376023129321382645952871594192325113874987 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G004082P04AtanPositive : QI := ⟨((4618202839632670794444515292533914576823233834873855286181539987248134556019796346727245887507390120785543412108079605557765616778901248374617020680812002617397335661517093057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4618202839635352892150776849094046788566884891462117245596225588100983154083655621836959031680331334989812094400300545922939081283127980923707662274650482513005350583867655999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G004082P04AtanValue : QI := ⟨((1721862277515 : Rat) / 1099511627776), ((1721862277517 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_18d5336c5e26b2d1 : q11EdgeS000G004082P04AtanSeries.lo = N3.frac (737765283947950577211768280045378541845274129262338971401754579039224442258047350989190203732183840980727807614758852230797374388753268608813564070904309675477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_62487dd7232e445b : q11EdgeS000G004082P04AtanSeries.hi = N3.frac (737765284088569740660752150123779958382407341180454195482668726295665040013078497563786715206115630083837950243164039376023129321382645952871594192325113874987) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P04AtanSeries_exact : atser q11EdgeS000G004082P04AtanRatio = q11EdgeS000G004082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G004082P04AtanRatio q11EdgeS000G004082P04AtanDown q11EdgeS000G004082P04AtanUp q11EdgeS000G004082P04AtanH0 q11EdgeS000G004082P04AtanP6 q11EdgeS000G004082P04AtanSeries
    q11EdgeS000G004082P04AtanDown_exact q11EdgeS000G004082P04AtanUp_exact q11EdgeS000G004082P04AtanH0_exact q11EdgeS000G004082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P04AtanDown = N3.frac (5246588483) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G004082P04AtanUp = N3.frac (1311647121) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G004082P04AtanH0 = N3.frac (8947427918362947423902581885077485005078673343736333008672281617533969404348080454405417725446362682636010148332782864324493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_44510614a0dea8f4
  have hBridge7 : q11EdgeS000G004082P04AtanP6 = N3.frac (435034819841312610796915379726611100793252102451001501247844420664384002007134147387009294502256472588510183013483761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_649daa0178078a3e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (5246588483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5246588483 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G004082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (5246588483 : Int) * (8947427918362947423902581885077485005078673343736333008672281617533969404348080454405417725446362682636010148332782864324493 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (46943472268955704168181805032211962390250964074166144951952731855886334738127009035240871251130942484959074925313900227304636548614119 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanH0) = N3.frac (46943472268955704168181805032211962390250964074166144951952731855886334738127009035240871251130942484959074925313900227304636548614119) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5246588483 : Int) * (435034819841312610796915379726611100793252102451001501247844420664384002007134147387009294502256472588510183013483761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2282448675483410631409757683199209490041828644834960548262650666033564313220078901516707508349494026595082724326766134170124563 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanP6) = N3.frac (2282448675483410631409757683199209490041828644834960548262650666033564313220078901516707508349494026595082724326766134170124563) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2282448675483410631409757683199209490041828644834960548262650666033564313220078901516707508349494026595082724326766134170124563 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2282448675483410631409757683199209490041828644834960548262650666033564313220078901516707508349494026595082724326766134170124563 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanP6) / (13 : Rat)) = N3.frac (2282448675483410631409757683199209490041828644834960548262650666033564313220078901516707508349494026595082724326766134170124563) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((46943472268955704168181805032211962390250964074166144951952731855886334738127009035240871251130942484959074925313900227304636548614119 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2282448675483410631409757683199209490041828644834960548262650666033564313220078901516707508349494026595082724326766134170124563 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (737765283947950577211768280045378541845274129262338971401754579039224442258047350989190203732183840980727807614758852230797374388753268608813564070904309675477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanH0) - ((q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanP6) / (13 : Rat))) = N3.frac (737765283947950577211768280045378541845274129262338971401754579039224442258047350989190203732183840980727807614758852230797374388753268608813564070904309675477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((46943472268955704168181805032211962390250964074166144951952731855886334738127009035240871251130942484959074925313900227304636548614119 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2282448675483410631409757683199209490041828644834960548262650666033564313220078901516707508349494026595082724326766134170124563 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (737765283947950577211768280061195911166374164938008592146325100805214314766753627588650372847796441671342954402269635263659367993057191888398053380703272897067 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanH0) + ((q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanP6) / (13 : Rat))) = N3.frac (737765283947950577211768280061195911166374164938008592146325100805214314766753627588650372847796441671342954402269635263659367993057191888398053380703272897067) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1311647121 : Int) * 1099511627776 - (5246588483 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G004082P04AtanUp - q11EdgeS000G004082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((737765283947950577211768280061195911166374164938008592146325100805214314766753627588650372847796441671342954402269635263659367993057191888398053380703272897067 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (737765284088569740660752150123779958382407341180454195482668726295665040013078497563786715206115630083837950243164039376023129321382645952871594192325113874987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanH0) + ((q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G004082P04AtanUp - q11EdgeS000G004082P04AtanDown)) = N3.frac (737765284088569740660752150123779958382407341180454195482668726295665040013078497563786715206115630083837950243164039376023129321382645952871594192325113874987) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G004082P04AtanSeries.lo = N3.frac (737765283947950577211768280045378541845274129262338971401754579039224442258047350989190203732183840980727807614758852230797374388753268608813564070904309675477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18d5336c5e26b2d1
  have hBridge52 : q11EdgeS000G004082P04AtanSeries.hi = N3.frac (737765284088569740660752150123779958382407341180454195482668726295665040013078497563786715206115630083837950243164039376023129321382645952871594192325113874987) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62487dd7232e445b
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (737765283947950577211768280045378541845274129262338971401754579039224442258047350989190203732183840980727807614758852230797374388753268608813564070904309675477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (737765283947950577211768280045378541845274129262338971401754579039224442258047350989190203732183840980727807614758852230797374388753268608813564070904309675477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanH0) - ((q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanP6) / (13 : Rat))) = q11EdgeS000G004082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (737765284088569740660752150123779958382407341180454195482668726295665040013078497563786715206115630083837950243164039376023129321382645952871594192325113874987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (737765284088569740660752150123779958382407341180454195482668726295665040013078497563786715206115630083837950243164039376023129321382645952871594192325113874987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanH0) + ((q11EdgeS000G004082P04AtanDown * q11EdgeS000G004082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G004082P04AtanUp - q11EdgeS000G004082P04AtanDown)) = q11EdgeS000G004082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4230d897ad72bd89 : q11EdgeS000G004082P04AtanShifted.lo = N3.frac (737765283947950577211768280045378541845274129262338971401754579039224442258047350989190203732183840980727807614758852230797374388753268608813564070904309675477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e92831bddb3897a8 : q11EdgeS000G004082P04AtanShifted.hi = N3.frac (737765284088569740660752150123779958382407341180454195482668726295665040013078497563786715206115630083837950243164039376023129321382645952871594192325113874987) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P04AtanShifted_exact : atanS q11EdgeS000G004082P04AtanReduced = q11EdgeS000G004082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G004082P04AtanReduced q11EdgeS000G004082P04AtanRatio q11EdgeS000G004082P04AtanIndex q11EdgeS000G004082P04AtanSeries q11EdgeS000G004082P04AtanShifted
    q11EdgeS000G004082P04AtanIndex_exact q11EdgeS000G004082P04AtanRatio_exact q11EdgeS000G004082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P04AtanSeries.lo = N3.frac (737765283947950577211768280045378541845274129262338971401754579039224442258047350989190203732183840980727807614758852230797374388753268608813564070904309675477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18d5336c5e26b2d1
  have hBridge5 : q11EdgeS000G004082P04AtanSeries.hi = N3.frac (737765284088569740660752150123779958382407341180454195482668726295665040013078497563786715206115630083837950243164039376023129321382645952871594192325113874987) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62487dd7232e445b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (737765283947950577211768280045378541845274129262338971401754579039224442258047350989190203732183840980727807614758852230797374388753268608813564070904309675477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (737765283947950577211768280045378541845274129262338971401754579039224442258047350989190203732183840980727807614758852230797374388753268608813564070904309675477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G004082P04AtanSeries.lo) = N3.frac (737765283947950577211768280045378541845274129262338971401754579039224442258047350989190203732183840980727807614758852230797374388753268608813564070904309675477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (737765284088569740660752150123779958382407341180454195482668726295665040013078497563786715206115630083837950243164039376023129321382645952871594192325113874987 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (737765284088569740660752150123779958382407341180454195482668726295665040013078497563786715206115630083837950243164039376023129321382645952871594192325113874987 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G004082P04AtanSeries.hi) = N3.frac (737765284088569740660752150123779958382407341180454195482668726295665040013078497563786715206115630083837950243164039376023129321382645952871594192325113874987) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G004082P04AtanShifted.lo = N3.frac (737765283947950577211768280045378541845274129262338971401754579039224442258047350989190203732183840980727807614758852230797374388753268608813564070904309675477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4230d897ad72bd89
  have hBridge17 : q11EdgeS000G004082P04AtanShifted.hi = N3.frac (737765284088569740660752150123779958382407341180454195482668726295665040013078497563786715206115630083837950243164039376023129321382645952871594192325113874987) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e92831bddb3897a8
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (737765283947950577211768280045378541845274129262338971401754579039224442258047350989190203732183840980727807614758852230797374388753268608813564070904309675477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (737765283947950577211768280045378541845274129262338971401754579039224442258047350989190203732183840980727807614758852230797374388753268608813564070904309675477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G004082P04AtanSeries.lo) = q11EdgeS000G004082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (737765284088569740660752150123779958382407341180454195482668726295665040013078497563786715206115630083837950243164039376023129321382645952871594192325113874987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (737765284088569740660752150123779958382407341180454195482668726295665040013078497563786715206115630083837950243164039376023129321382645952871594192325113874987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G004082P04AtanSeries.hi) = q11EdgeS000G004082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G004082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6791503fb2df88c6 : q11EdgeS000G004082P04AtanPositive.lo = N3.frac (4618202839632670794444515292533914576823233834873855286181539987248134556019796346727245887507390120785543412108079605557765616778901248374617020680812002617397335661517093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f96f2344a30ba612 : q11EdgeS000G004082P04AtanPositive.hi = N3.frac (4618202839635352892150776849094046788566884891462117245596225588100983154083655621836959031680331334989812094400300545922939081283127980923707662274650482513005350583867655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P04AtanPositive_exact : atanP q11EdgeS000G004082P04AtanMagnitude = q11EdgeS000G004082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G004082P04AtanMagnitude q11EdgeS000G004082P04AtanReduced q11EdgeS000G004082P04AtanShifted q11EdgeS000G004082P04AtanPositive
    q11EdgeS000G004082P04AtanReduced_exact q11EdgeS000G004082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P04AtanMagnitude = N3.frac (82819463811841307891) (395193315000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (395193315000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395193314999999999 rfl
  have hInt7 : (1 : Int) * 395193315000000000 < (82819463811841307891 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82424270496841307890 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G004082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G004082P04AtanShifted.lo = N3.frac (737765283947950577211768280045378541845274129262338971401754579039224442258047350989190203732183840980727807614758852230797374388753268608813564070904309675477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4230d897ad72bd89
  have hBridge24 : q11EdgeS000G004082P04AtanShifted.hi = N3.frac (737765284088569740660752150123779958382407341180454195482668726295665040013078497563786715206115630083837950243164039376023129321382645952871594192325113874987) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e92831bddb3897a8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (737765284088569740660752150123779958382407341180454195482668726295665040013078497563786715206115630083837950243164039376023129321382645952871594192325113874987 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4618202839632670794444515292533914576823233834873855286181539987248134556019796346727245887507390120785543412108079605557765616778901248374617020680812002617397335661517093057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G004082P04AtanShifted.hi) = N3.frac (4618202839632670794444515292533914576823233834873855286181539987248134556019796346727245887507390120785543412108079605557765616778901248374617020680812002617397335661517093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (737765283947950577211768280045378541845274129262338971401754579039224442258047350989190203732183840980727807614758852230797374388753268608813564070904309675477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4618202839635352892150776849094046788566884891462117245596225588100983154083655621836959031680331334989812094400300545922939081283127980923707662274650482513005350583867655999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G004082P04AtanShifted.lo) = N3.frac (4618202839635352892150776849094046788566884891462117245596225588100983154083655621836959031680331334989812094400300545922939081283127980923707662274650482513005350583867655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G004082P04AtanPositive.lo = N3.frac (4618202839632670794444515292533914576823233834873855286181539987248134556019796346727245887507390120785543412108079605557765616778901248374617020680812002617397335661517093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6791503fb2df88c6
  have hBridge46 : q11EdgeS000G004082P04AtanPositive.hi = N3.frac (4618202839635352892150776849094046788566884891462117245596225588100983154083655621836959031680331334989812094400300545922939081283127980923707662274650482513005350583867655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f96f2344a30ba612
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4618202839632670794444515292533914576823233834873855286181539987248134556019796346727245887507390120785543412108079605557765616778901248374617020680812002617397335661517093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4618202839632670794444515292533914576823233834873855286181539987248134556019796346727245887507390120785543412108079605557765616778901248374617020680812002617397335661517093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G004082P04AtanShifted.hi) = q11EdgeS000G004082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4618202839635352892150776849094046788566884891462117245596225588100983154083655621836959031680331334989812094400300545922939081283127980923707662274650482513005350583867655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4618202839635352892150776849094046788566884891462117245596225588100983154083655621836959031680331334989812094400300545922939081283127980923707662274650482513005350583867655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G004082P04AtanShifted.lo) = q11EdgeS000G004082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G004082P04AtanValue_exact : atanI q11EdgeS000G004082P04AtanArgument = q11EdgeS000G004082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G004082P04AtanArgument q11EdgeS000G004082P04AtanMagnitude q11EdgeS000G004082P04AtanPositive q11EdgeS000G004082P04AtanValue
    q11EdgeS000G004082P04AtanMagnitude_exact q11EdgeS000G004082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P04AtanArgument = N3.frac (82819463811841307891) (395193315000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (395193315000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395193314999999999 rfl
  have hInt7 : (0 : Int) * 395193315000000000 ≤ (82819463811841307891 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82819463811841307891 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G004082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G004082P04AtanPositive.lo = N3.frac (4618202839632670794444515292533914576823233834873855286181539987248134556019796346727245887507390120785543412108079605557765616778901248374617020680812002617397335661517093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6791503fb2df88c6
  have hBridge10 : q11EdgeS000G004082P04AtanPositive.hi = N3.frac (4618202839635352892150776849094046788566884891462117245596225588100983154083655621836959031680331334989812094400300545922939081283127980923707662274650482513005350583867655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f96f2344a30ba612
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1721862277515 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4618202839632670794444515292533914576823233834873855286181539987248134556019796346727245887507390120785543412108079605557765616778901248374617020680812002617397335661517093057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 250851451214186281894842135649938731055793433792301538518960946307553349886231858274355747188002367967298278908419424947706568169460422917127832510428493760112748749737951232 rfl
  have hInt13 : (4618202839632670794444515292533914576823233834873855286181539987248134556019796346727245887507390120785543412108079605557765616778901248374617020680812002617397335661517093057 : Int) * 1099511627776 < ((1721862277515 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2698146147439447928800040462222045345176179385487895530326536247210253587294739448219982278988404687209935534822099443024497258252727727684615837994840344639887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G004082P04AtanPositive.lo) = N3.frac (1721862277515) 1099511627776 := root129_rdn_cert (1721862277515 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1721862277517 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4618202839635352892150776849094046788566884891462117245596225588100983154083655621836959031680331334989812094400300545922939081283127980923707662274650482513005350583867655999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 250851467426472032242418897810831117526016625252317662657639656463219985181360689793581404304946747568497508323200374619194278971725439724942244050578695865878453218101428223 rfl
  have hInt17 : (4618202839635352892150776849094046788566884891462117245596225588100983154083655621836959031680331334989812094400300545922939081283127980923707662274650482513005350583867655999 : Int) * 1099511627776 ≤ (1721862277517 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2698146131227162178452463700061152958705956194027879406187857537054586951999610616700756621871460307608736305407318493353009547450462710876801426454690142534121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G004082P04AtanPositive.hi) = N3.frac (1721862277517) 1099511627776 := root129_rup_cert (1721862277517 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G004082P04AtanValue.lo = N3.frac (1721862277515) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G004082P04AtanValue.hi = N3.frac (1721862277517) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1721862277515 : Int) * 1099511627776 = (1721862277515 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G004082P04AtanPositive.lo) = q11EdgeS000G004082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1721862277517 : Int) * 1099511627776 = (1721862277517 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G004082P04AtanPositive.hi) = q11EdgeS000G004082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G004082P04 : EV := ⟨⟨((-888540005777 : Rat) / 1099511627776), ((-888540004545 : Rat) / 1099511627776)⟩, ⟨((554857075365 : Rat) / 1099511627776), ((1109714152217 : Rat) / 2199023255552)⟩, ⟨((1721862277515 : Rat) / 1099511627776), ((1721862277517 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G004082P04AtU_exact : edge q11EdgeS000G004082P04U q11EdgeS000G004082Y = q11EdgeS000G004082P04 := by
  refine q11Edge082_exact q11EdgeS000G004082P04U q11EdgeS000G004082Y q11EdgeS000G004082P04LogArgument q11EdgeS000G004082P04AtanArgument q11EdgeS000G004082P04LogValue q11EdgeS000G004082P04AtanValue q11EdgeS000G004082P04
    q11EdgeS000G004082P04LogArgument_exact q11EdgeS000G004082P04AtanArgument_exact q11EdgeS000G004082P04LogValue_exact q11EdgeS000G004082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P04U = N3.frac (82819463811841307891) (50000595632258045000) := rfl
  have hBridge5 : q11EdgeS000G004082Y = N3.frac (79038663000000) (10000119126451609) := rfl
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
  have hInt17 : 0 < (50000595632258045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50000595632258044999 rfl
  have hInt18 : (0 : Int) * 50000595632258045000 ≤ (82819463811841307891 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82819463811841307891 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G004082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10000119126451609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10000119126451608 rfl
  have hInt22 : (0 : Int) * 10000119126451609 ≤ (79038663000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79038663000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G004082P04LogValue.lo = N3.frac (554857075365) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G004082P04LogValue.hi = N3.frac (1109714152217) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (554857075365 : Int) * (1099511627776 : Int) = (554857075365 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P04LogValue.lo) = N3.frac (554857075365) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1109714152217 : Int) * (2199023255552 : Int) = (1109714152217 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P04LogValue.hi) = N3.frac (1109714152217) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G004082P04AtanValue.lo = N3.frac (1721862277515) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G004082P04AtanValue.hi = N3.frac (1721862277517) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((554857075365 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-544654552411 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P04LogValue.lo) - (1 : Rat)) = N3.frac (-544654552411) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3233896252552564644260085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (82819463811841307891 : Int) * (-544654552411 : Int) * (3233896252552564644260085760000 : Int) = (-2653411646668084674772555727953 : Int) * 50000595632258045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P04LogValue.lo) - (1 : Rat))) = N3.frac (-2653411646668084674772555727953) (3233896252552564644260085760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (171800738416854996726317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79038663000000 : Int) * (1721862277515 : Int) * (171800738416854996726317056 : Int) = (2126463941951883788203125 : Int) * 10000119126451609 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G004082Y * q11EdgeS000G004082P04AtanValue.lo) = N3.frac (2126463941951883788203125) (171800738416854996726317056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3233896252552564644260085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (171800738416854996726317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (279067189306566492144271360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2653411646668084674772555727953 : Int) * 171800738416854996726317056 + (2126463941951883788203125 : Int) * 3233896252552564644260085760000) * (279067189306566492144271360000 : Int) = (-225520454476816429740652017133 : Int) * 3233896252552564644260085760000 * 171800738416854996726317056 := rfl
  have hBridge57 : ((q11EdgeS000G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P04AtanValue.lo)) = N3.frac (-225520454476816429740652017133) (279067189306566492144271360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1109714152217 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089309103335 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1089309103335) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21990494517357439580968583168000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (82819463811841307891 : Int) * (-1089309103335 : Int) * (21990494517357439580968583168000 : Int) = (-18043199172712467250811773983297 : Int) * 50000595632258045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P04LogValue.hi) - (1 : Rat))) = N3.frac (-18043199172712467250811773983297) (21990494517357439580968583168000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (171800738416854996726317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79038663000000 : Int) * (1721862277517 : Int) * (171800738416854996726317056 : Int) = (2126463941954353746421875 : Int) * 10000119126451609 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G004082Y * q11EdgeS000G004082P04AtanValue.hi) = N3.frac (2126463941954353746421875) (171800738416854996726317056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21990494517357439580968583168000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (171800738416854996726317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21990494517357439580968583168000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-18043199172712467250811773983297 : Int) * 171800738416854996726317056 + (2126463941954353746421875 : Int) * 21990494517357439580968583168000) * (21990494517357439580968583168000 : Int) = (-17771011788142309971269773983297 : Int) * 21990494517357439580968583168000 * 171800738416854996726317056 := rfl
  have hBridge77 : ((q11EdgeS000G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P04AtanValue.hi)) = N3.frac (-17771011788142309971269773983297) (21990494517357439580968583168000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (279067189306566492144271360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-888540005777 : Int) * 279067189306566492144271360000 ≤ (-225520454476816429740652017133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40004435420462454372976033792 rfl
  have hInt80 : (-225520454476816429740652017133 : Int) * 1099511627776 < ((-888540005777 : Int)+1) * 279067189306566492144271360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239062753886104037771295326207 rfl
  have hBridge81 : (rdn ((q11EdgeS000G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P04AtanValue.lo))) = N3.frac (-888540005777) 1099511627776 := root129_rdn_cert (-888540005777 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21990494517357439580968583168000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-888540004545 : Int)-1) * 21990494517357439580968583168000 < (-17771011788142309971269773983297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14731749533160237175399176470527 rfl
  have hInt84 : (-17771011788142309971269773983297 : Int) * 1099511627776 ≤ (-888540004545 : Int) * 21990494517357439580968583168000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7258744984197202405569406697472 rfl
  have hBridge85 : (rup ((q11EdgeS000G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P04AtanValue.hi))) = N3.frac (-888540004545) 1099511627776 := root129_rup_cert (-888540004545 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G004082P04.g.lo = N3.frac (-888540005777) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-888540005777 : Int) * 1099511627776 = (-888540005777 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P04AtanValue.lo))) = q11EdgeS000G004082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G004082P04.g.hi = N3.frac (-888540004545) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-888540004545 : Int) * 1099511627776 = (-888540004545 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P04AtanValue.hi))) = q11EdgeS000G004082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G004082P04.l.lo = N3.frac (554857075365) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (554857075365 : Int) * 1099511627776 = (554857075365 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P04LogValue.lo) = q11EdgeS000G004082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G004082P04.l.hi = N3.frac (1109714152217) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1109714152217 : Int) * 2199023255552 = (1109714152217 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P04LogValue.hi) = q11EdgeS000G004082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G004082P04.a.lo = N3.frac (1721862277515) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1721862277515 : Int) * 1099511627776 = (1721862277515 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G004082P04AtanValue.lo = q11EdgeS000G004082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G004082P04.a.hi = N3.frac (1721862277517) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1721862277517 : Int) * 1099511627776 = (1721862277517 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G004082P04AtanValue.hi = q11EdgeS000G004082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G004082P04_exact : edge (q11EdgeS000G004082X - pinnedEdge 4) q11EdgeS000G004082Y = q11EdgeS000G004082P04 := by
  rw [q11EdgeS000G004082P04U_exact]
  exact q11EdgeS000G004082P04AtU_exact

end Li2Lean.P0.Q11Data
end
