/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G004.Coordinates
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
def q11EdgeS003G004082P00U : Rat := ((2690910648447018397191 : Rat) / 1261467645059924045000)
def q11EdgeS003G004082P00LogArgument : Rat := ((7316171964748987639386760826963210636690481 : Rat) / 1591300619533030512853638941169162025000000)
def q11EdgeS003G004082P00AtanArgument : Rat := ((896970216149006132397 : Rat) / 91391615725000000000)
theorem q11EdgeS003G004082P00U_exact : q11EdgeS003G004082X - pinnedEdge 0 = q11EdgeS003G004082P00U := by
  have hBridge1 : q11EdgeS003G004082X = N3.frac (3006277559711999408441) (1261467645059924045000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006277559711999408441 : Int) * 32 - (8 : Int) * 1261467645059924045000) * (1261467645059924045000 : Int) = (2690910648447018397191 : Int) * 1261467645059924045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G004082X - pinnedEdge 0) = N3.frac (2690910648447018397191) (1261467645059924045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G004082P00U = N3.frac (2690910648447018397191) (1261467645059924045000) := rfl
  have hInt9 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2690910648447018397191 : Int) * 1261467645059924045000 = (2690910648447018397191 : Int) * 1261467645059924045000 := rfl
  have hBridge12 : (q11EdgeS003G004082X - pinnedEdge 0) = q11EdgeS003G004082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G004082P00LogArgument_exact : q11EdgeS003G004082P00U ^ 2 + q11EdgeS003G004082Y ^ 2 = q11EdgeS003G004082P00LogArgument := by
  have hBridge1 : q11EdgeS003G004082P00U = N3.frac (2690910648447018397191) (1261467645059924045000) := rfl
  have hInt2 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2690910648447018397191 : Int) * (2690910648447018397191 : Int) * (1591300619533030512853638941169162025000000 : Int) = (7241000117925553033906135826963210636690481 : Int) * 1261467645059924045000 * 1261467645059924045000 := rfl
  have hBridge6 : (q11EdgeS003G004082P00U * q11EdgeS003G004082P00U) = N3.frac (7241000117925553033906135826963210636690481) (1591300619533030512853638941169162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P00U ^ 2) = (q11EdgeS003G004082P00U * q11EdgeS003G004082P00U) := pow_two q11EdgeS003G004082P00U
  have hBridge8 : (q11EdgeS003G004082P00U ^ 2) = N3.frac (7241000117925553033906135826963210636690481) (1591300619533030512853638941169162025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
  have hInt10 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63652024781321220514145557646766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (54834969435000000 : Int) * (54834969435000000 : Int) * (63652024781321220514145557646766481 : Int) = (3006873872937384219225000000000000 : Int) * 252293529011984809 * 252293529011984809 := rfl
  have hBridge14 : (q11EdgeS003G004082Y * q11EdgeS003G004082Y) = N3.frac (3006873872937384219225000000000000) (63652024781321220514145557646766481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G004082Y ^ 2) = (q11EdgeS003G004082Y * q11EdgeS003G004082Y) := pow_two q11EdgeS003G004082Y
  have hBridge16 : (q11EdgeS003G004082Y ^ 2) = N3.frac (3006873872937384219225000000000000) (63652024781321220514145557646766481) := hBridge15.trans hBridge14
  have hInt17 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63652024781321220514145557646766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7241000117925553033906135826963210636690481 : Int) * 63652024781321220514145557646766481 + (3006873872937384219225000000000000 : Int) * 1591300619533030512853638941169162025000000) * (1591300619533030512853638941169162025000000 : Int) = (7316171964748987639386760826963210636690481 : Int) * 1591300619533030512853638941169162025000000 * 63652024781321220514145557646766481 := rfl
  have hBridge21 : ((q11EdgeS003G004082P00U ^ 2) + (q11EdgeS003G004082Y ^ 2)) = N3.frac (7316171964748987639386760826963210636690481) (1591300619533030512853638941169162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G004082P00LogArgument = N3.frac (7316171964748987639386760826963210636690481) (1591300619533030512853638941169162025000000) := rfl
  have hInt23 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7316171964748987639386760826963210636690481 : Int) * 1591300619533030512853638941169162025000000 = (7316171964748987639386760826963210636690481 : Int) * 1591300619533030512853638941169162025000000 := rfl
  have hBridge26 : ((q11EdgeS003G004082P00U ^ 2) + (q11EdgeS003G004082Y ^ 2)) = q11EdgeS003G004082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G004082P00AtanArgument_exact : q11EdgeS003G004082P00U / q11EdgeS003G004082Y = q11EdgeS003G004082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G004082P00U = N3.frac (2690910648447018397191) (1261467645059924045000) := rfl
  have hBridge2 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91391615725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (54834969435000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2690910648447018397191 : Int) * 252293529011984809 * (91391615725000000000 : Int) = (896970216149006132397 : Int) * 1261467645059924045000 * (54834969435000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G004082P00U / q11EdgeS003G004082Y) = N3.frac (896970216149006132397) (91391615725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G004082P00AtanArgument = N3.frac (896970216149006132397) (91391615725000000000) := rfl
  have hInt10 : (91391615725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (91391615725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (896970216149006132397 : Int) * 91391615725000000000 = (896970216149006132397 : Int) * 91391615725000000000 := rfl
  have hBridge13 : (q11EdgeS003G004082P00U / q11EdgeS003G004082Y) = q11EdgeS003G004082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G004082P00LogK : Int := 2
def q11EdgeS003G004082P00LogDown : Rat := ((1263780087701 : Rat) / 1099511627776)
def q11EdgeS003G004082P00LogUp : Rat := ((631890043851 : Rat) / 549755813888)
def q11EdgeS003G004082P00LogY : Rat := ((164268459925 : Rat) / 2363291715477)
theorem q11EdgeS003G004082P00LogK_exact : logRed q11EdgeS003G004082P00LogArgument = q11EdgeS003G004082P00LogK := by
  have hBridge1 : q11EdgeS003G004082P00LogArgument = N3.frac (7316171964748987639386760826963210636690481) (1591300619533030512853638941169162025000000) := rfl
  have hInt2 : (1591300619533030512853638941169162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (37468172059235234162009343412110598707921 : Int) * 7316171964748987639386760826963210636690481 + (-172263861790370025994178330275132220520728 : Int) * 1591300619533030512853638941169162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G004082P00LogArgument.num = (7316171964748987639386760826963210636690481 : Int) ∧ q11EdgeS003G004082P00LogArgument.den = (1591300619533030512853638941169162025000000 : Nat) := N3.canonical hInt2 (37468172059235234162009343412110598707921) (-172263861790370025994178330275132220520728) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7316171964748987639386760826963210636690481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7316171964748987639386760826963210636690481 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7316171964748987639386760826963210636690481 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1591300619533030512853638941169162025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1591300619533030512853638941169162025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1591300619533030512853638941169162025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6365202478132122051414555764676648100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7316171964748987639386760826963210636690481 : Int) * 1 * (6365202478132122051414555764676648100000000 : Int) = (7316171964748987639386760826963210636690481 : Int) * 1591300619533030512853638941169162025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G004082P00LogArgument / pow2z (2 : Int)) = N3.frac (7316171964748987639386760826963210636690481) (6365202478132122051414555764676648100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6365202478132122051414555764676648100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6365202478132122051414555764676648099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7316171964748987639386760826963210636690481 : Int) * 3 ≤ (4 : Int) * 6365202478132122051414555764676648100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3512294018281525287497940577816960489928557 rfl
  have hBridge42 : (q11EdgeS003G004082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6365202478132122051414555764676648100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6365202478132122051414555764676648099999999 rfl
  have hInt45 : (2 : Int) * 6365202478132122051414555764676648100000000 ≤ (7316171964748987639386760826963210636690481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9218110937982718815331170951536335710071443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G004082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G004082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G004082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7316171964748987639386760826963210636690481 : Int) - (Nat.log2 1591300619533030512853638941169162025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G004082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G004082P00LogDown_exact : rdn (q11EdgeS003G004082P00LogArgument / pow2z q11EdgeS003G004082P00LogK) = q11EdgeS003G004082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G004082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G004082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G004082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P00LogArgument = N3.frac (7316171964748987639386760826963210636690481) (1591300619533030512853638941169162025000000) := rfl
  have hInt10 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6365202478132122051414555764676648100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7316171964748987639386760826963210636690481 : Int) * 1 * (6365202478132122051414555764676648100000000 : Int) = (7316171964748987639386760826963210636690481 : Int) * 1591300619533030512853638941169162025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P00LogArgument / pow2z q11EdgeS003G004082P00LogK) = N3.frac (7316171964748987639386760826963210636690481) (6365202478132122051414555764676648100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6365202478132122051414555764676648100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1263780087701 : Int) * 6365202478132122051414555764676648100000000 ≤ (7316171964748987639386760826963210636690481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1859749828317771887302144289993095694400256 rfl
  have hInt18 : (7316171964748987639386760826963210636690481 : Int) * 1099511627776 < ((1263780087701 : Int)+1) * 6365202478132122051414555764676648100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4505452649814350164112411474683552405599743 rfl
  have hBridge19 : (rdn (q11EdgeS003G004082P00LogArgument / pow2z q11EdgeS003G004082P00LogK)) = N3.frac (1263780087701) 1099511627776 := root129_rdn_cert (1263780087701 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G004082P00LogDown = N3.frac (1263780087701) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1263780087701 : Int) * 1099511627776 = (1263780087701 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G004082P00LogArgument / pow2z q11EdgeS003G004082P00LogK)) = q11EdgeS003G004082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G004082P00LogUp_exact : rup (q11EdgeS003G004082P00LogArgument / pow2z q11EdgeS003G004082P00LogK) = q11EdgeS003G004082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G004082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G004082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G004082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P00LogArgument = N3.frac (7316171964748987639386760826963210636690481) (1591300619533030512853638941169162025000000) := rfl
  have hInt10 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6365202478132122051414555764676648100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7316171964748987639386760826963210636690481 : Int) * 1 * (6365202478132122051414555764676648100000000 : Int) = (7316171964748987639386760826963210636690481 : Int) * 1591300619533030512853638941169162025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P00LogArgument / pow2z q11EdgeS003G004082P00LogK) = N3.frac (7316171964748987639386760826963210636690481) (6365202478132122051414555764676648100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6365202478132122051414555764676648100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1263780087702 : Int)-1) * 6365202478132122051414555764676648100000000 < (7316171964748987639386760826963210636690481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1859749828317771887302144289993095694400255 rfl
  have hInt18 : (7316171964748987639386760826963210636690481 : Int) * 1099511627776 ≤ (1263780087702 : Int) * 6365202478132122051414555764676648100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4505452649814350164112411474683552405599744 rfl
  have hBridge19 : (rup (q11EdgeS003G004082P00LogArgument / pow2z q11EdgeS003G004082P00LogK)) = N3.frac (1263780087702) 1099511627776 := root129_rup_cert (1263780087702 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G004082P00LogUp = N3.frac (631890043851) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1263780087702 : Int) * 549755813888 = (631890043851 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G004082P00LogArgument / pow2z q11EdgeS003G004082P00LogK)) = q11EdgeS003G004082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G004082P00LogY_exact : logCoordinate q11EdgeS003G004082P00LogDown = q11EdgeS003G004082P00LogY := by
  have hBridge1 : q11EdgeS003G004082P00LogDown = N3.frac (1263780087701) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1263780087701 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (164268459925 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G004082P00LogDown - (1 : Rat)) = N3.frac (164268459925) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1263780087701 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2363291715477 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G004082P00LogDown + (1 : Rat)) = N3.frac (2363291715477) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (164268459925 : Int) * 1099511627776 * (2363291715477 : Int) = (164268459925 : Int) * 1099511627776 * (2363291715477 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G004082P00LogDown - (1 : Rat)) / (q11EdgeS003G004082P00LogDown + (1 : Rat))) = N3.frac (164268459925) (2363291715477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G004082P00LogDown = ((q11EdgeS003G004082P00LogDown - (1 : Rat)) / (q11EdgeS003G004082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G004082P00LogDown = N3.frac (164268459925) (2363291715477) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G004082P00LogY = N3.frac (164268459925) (2363291715477) := rfl
  have hInt23 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (164268459925 : Int) * 2363291715477 = (164268459925 : Int) * 2363291715477 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G004082P00LogDown = q11EdgeS003G004082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G004082P00LogH0 : Rat := ((2217701718990684824026300944726579199891003372127470297395281623261331669032258788230478730638765418266050154904015359818732 : Rat) / 2214125565282328451594365658302589403011284244237511425923102593832136979151729448083305335736202370898874183985734754506857)
def q11EdgeS003G004082P00LogH1 : Rat := ((132528049476866272205584933857622206161359250606586369670857293462220879264592328917423810725469211 : Rat) / 396430975750422306357122665771403870526636613961060920146125737122721247672821955061781939701219633)
def q11EdgeS003G004082P00LogH2 : Rat := ((71225371575747988054255754787006322444175298958388648892056995641398947552 : Rat) / 354897484132505347028424002273413179402318790926696733086461283531127065885)
def q11EdgeS003G004082P00LogH3 : Rat := ((1822365792452706186253559743059591854738377085459 : Rat) / 12708615819453680654030693778949180769741058595713)
def q11EdgeS003G004082P00LogH4 : Rat := ((761475088879007638441524 : Rat) / 6826291672984937414968091)
def q11EdgeS003G004082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G004082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G004082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G004082P00LogP1 : Rat := ((26984126926131331005625 : Rat) / 5585147732442221521337529)
def q11EdgeS003G004082P00LogP2 : Rat := ((728143105965565914526225687750538473781640625 : Rat) / 31193875193204488878075339275602534616637143825841)
def q11EdgeS003G004082P00LogP3 : Rat := ((19648305991762326189340309822159125616378099295414964309943603515625 : Rat) / 174222401301411715813953601116039197161138315545832941696990084642553286889)
def q11EdgeS003G004082P00LogP4 : Rat := ((530192382765181352102898687713741670045817838670078200529971152381943201855493316650390625 : Rat) / 973057849569218388331119270529809500383562597904422258540490445664861244287835707878919306539357281)
def q11EdgeS003G004082P00LogP5 : Rat := ((14306778551803659157356181386993612872026499319806965398024527425665834108786031081630164095686631107330322265625 : Rat) / 5434671842056624381186170252197264898300424963128437136356706366678881676099699554386294914988860364933600269783167124698649)
def q11EdgeS003G004082P00LogP6 : Rat := ((386055928345923328547803960852004702707934230955059004706502584961937037228370440911200710058119058836561639012302985250949859619140625 : Rat) / 30353445115230146728122353807976784427194844071873189162826703833018841711785057088684620434169151322226981142372870823712816317355143843857539298321)
theorem q11EdgeS003G004082P00LogH6_exact : hsum (q11EdgeS003G004082P00LogY ^ 2) 6 0 = q11EdgeS003G004082P00LogH6 := by
  have hBridge1 : q11EdgeS003G004082P00LogY = N3.frac (164268459925) (2363291715477) := rfl
  have hInt2 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164268459925 : Int) * (164268459925 : Int) * (5585147732442221521337529 : Int) = (26984126926131331005625 : Int) * 2363291715477 * 2363291715477 := rfl
  have hBridge6 : (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogY) = N3.frac (26984126926131331005625) (5585147732442221521337529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P00LogY ^ 2) = (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogY) := pow_two q11EdgeS003G004082P00LogY
  have hBridge8 : (q11EdgeS003G004082P00LogY ^ 2) = N3.frac (26984126926131331005625) (5585147732442221521337529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G004082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G004082P00LogH5_exact : hsum (q11EdgeS003G004082P00LogY ^ 2) 5 1 = q11EdgeS003G004082P00LogH5 := by
  have hBridge1 : q11EdgeS003G004082P00LogY = N3.frac (164268459925) (2363291715477) := rfl
  have hInt2 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164268459925 : Int) * (164268459925 : Int) * (5585147732442221521337529 : Int) = (26984126926131331005625 : Int) * 2363291715477 * 2363291715477 := rfl
  have hBridge6 : (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogY) = N3.frac (26984126926131331005625) (5585147732442221521337529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P00LogY ^ 2) = (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogY) := pow_two q11EdgeS003G004082P00LogY
  have hBridge8 : (q11EdgeS003G004082P00LogY ^ 2) = N3.frac (26984126926131331005625) (5585147732442221521337529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26984126926131331005625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5585147732442221521337529 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G004082P00LogY ^ 2) * q11EdgeS003G004082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G004082P00LogY ^ 2) * q11EdgeS003G004082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G004082P00LogY ^ 2) * q11EdgeS003G004082P00LogH6)) = q11EdgeS003G004082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P00LogY ^ 2) 5 0 q11EdgeS003G004082P00LogH6 q11EdgeS003G004082P00LogH5 q11EdgeS003G004082P00LogH6_exact hBridge32
theorem q11EdgeS003G004082P00LogH4_exact : hsum (q11EdgeS003G004082P00LogY ^ 2) 4 2 = q11EdgeS003G004082P00LogH4 := by
  have hBridge1 : q11EdgeS003G004082P00LogY = N3.frac (164268459925) (2363291715477) := rfl
  have hInt2 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164268459925 : Int) * (164268459925 : Int) * (5585147732442221521337529 : Int) = (26984126926131331005625 : Int) * 2363291715477 * 2363291715477 := rfl
  have hBridge6 : (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogY) = N3.frac (26984126926131331005625) (5585147732442221521337529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P00LogY ^ 2) = (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogY) := pow_two q11EdgeS003G004082P00LogY
  have hBridge8 : (q11EdgeS003G004082P00LogY ^ 2) = N3.frac (26984126926131331005625) (5585147732442221521337529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P00LogH4 = N3.frac (761475088879007638441524) (6826291672984937414968091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61436625056864436734712819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26984126926131331005625 : Int) * (1 : Int) * (61436625056864436734712819 : Int) = (26984126926131331005625 : Int) * 5585147732442221521337529 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G004082P00LogY ^ 2) * q11EdgeS003G004082P00LogH5) = N3.frac (26984126926131331005625) (61436625056864436734712819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61436625056864436734712819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6826291672984937414968091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61436625056864436734712819 + (26984126926131331005625 : Int) * 9) * (6826291672984937414968091 : Int) = (761475088879007638441524 : Int) * 9 * 61436625056864436734712819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G004082P00LogY ^ 2) * q11EdgeS003G004082P00LogH5)) = N3.frac (761475088879007638441524) (6826291672984937414968091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6826291672984937414968091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6826291672984937414968091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (761475088879007638441524 : Int) * 6826291672984937414968091 = (761475088879007638441524 : Int) * 6826291672984937414968091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G004082P00LogY ^ 2) * q11EdgeS003G004082P00LogH5)) = q11EdgeS003G004082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P00LogY ^ 2) 4 1 q11EdgeS003G004082P00LogH5 q11EdgeS003G004082P00LogH4 q11EdgeS003G004082P00LogH5_exact hBridge32
theorem q11EdgeS003G004082P00LogH3_exact : hsum (q11EdgeS003G004082P00LogY ^ 2) 3 3 = q11EdgeS003G004082P00LogH3 := by
  have hBridge1 : q11EdgeS003G004082P00LogY = N3.frac (164268459925) (2363291715477) := rfl
  have hInt2 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164268459925 : Int) * (164268459925 : Int) * (5585147732442221521337529 : Int) = (26984126926131331005625 : Int) * 2363291715477 * 2363291715477 := rfl
  have hBridge6 : (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogY) = N3.frac (26984126926131331005625) (5585147732442221521337529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P00LogY ^ 2) = (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogY) := pow_two q11EdgeS003G004082P00LogY
  have hBridge8 : (q11EdgeS003G004082P00LogY ^ 2) = N3.frac (26984126926131331005625) (5585147732442221521337529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P00LogH3 = N3.frac (1822365792452706186253559743059591854738377085459) (12708615819453680654030693778949180769741058595713) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P00LogH4 = N3.frac (761475088879007638441524) (6826291672984937414968091) := rfl
  have hInt19 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6826291672984937414968091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12708615819453680654030693778949180769741058595713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26984126926131331005625 : Int) * (761475088879007638441524 : Int) * (12708615819453680654030693778949180769741058595713 : Int) = (6849246816466092820603488923994601918225857500 : Int) * 5585147732442221521337529 * 6826291672984937414968091 := rfl
  have hBridge23 : ((q11EdgeS003G004082P00LogY ^ 2) * q11EdgeS003G004082P00LogH4) = N3.frac (6849246816466092820603488923994601918225857500) (12708615819453680654030693778949180769741058595713) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12708615819453680654030693778949180769741058595713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12708615819453680654030693778949180769741058595713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12708615819453680654030693778949180769741058595713 + (6849246816466092820603488923994601918225857500 : Int) * 7) * (12708615819453680654030693778949180769741058595713 : Int) = (1822365792452706186253559743059591854738377085459 : Int) * 7 * 12708615819453680654030693778949180769741058595713 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G004082P00LogY ^ 2) * q11EdgeS003G004082P00LogH4)) = N3.frac (1822365792452706186253559743059591854738377085459) (12708615819453680654030693778949180769741058595713) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12708615819453680654030693778949180769741058595713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12708615819453680654030693778949180769741058595713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1822365792452706186253559743059591854738377085459 : Int) * 12708615819453680654030693778949180769741058595713 = (1822365792452706186253559743059591854738377085459 : Int) * 12708615819453680654030693778949180769741058595713 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G004082P00LogY ^ 2) * q11EdgeS003G004082P00LogH4)) = q11EdgeS003G004082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P00LogY ^ 2) 3 2 q11EdgeS003G004082P00LogH4 q11EdgeS003G004082P00LogH3 q11EdgeS003G004082P00LogH4_exact hBridge32
theorem q11EdgeS003G004082P00LogH2_exact : hsum (q11EdgeS003G004082P00LogY ^ 2) 2 4 = q11EdgeS003G004082P00LogH2 := by
  have hBridge1 : q11EdgeS003G004082P00LogY = N3.frac (164268459925) (2363291715477) := rfl
  have hInt2 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164268459925 : Int) * (164268459925 : Int) * (5585147732442221521337529 : Int) = (26984126926131331005625 : Int) * 2363291715477 * 2363291715477 := rfl
  have hBridge6 : (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogY) = N3.frac (26984126926131331005625) (5585147732442221521337529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P00LogY ^ 2) = (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogY) := pow_two q11EdgeS003G004082P00LogY
  have hBridge8 : (q11EdgeS003G004082P00LogY ^ 2) = N3.frac (26984126926131331005625) (5585147732442221521337529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P00LogH2 = N3.frac (71225371575747988054255754787006322444175298958388648892056995641398947552) (354897484132505347028424002273413179402318790926696733086461283531127065885) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P00LogH3 = N3.frac (1822365792452706186253559743059591854738377085459) (12708615819453680654030693778949180769741058595713) := rfl
  have hInt19 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12708615819453680654030693778949180769741058595713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70979496826501069405684800454682635880463758185339346617292256706225413177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26984126926131331005625 : Int) * (1822365792452706186253559743059591854738377085459 : Int) * (70979496826501069405684800454682635880463758185339346617292256706225413177 : Int) = (49174949849383729714190866464737312742308154609860454952947787034706875 : Int) * 5585147732442221521337529 * 12708615819453680654030693778949180769741058595713 := rfl
  have hBridge23 : ((q11EdgeS003G004082P00LogY ^ 2) * q11EdgeS003G004082P00LogH3) = N3.frac (49174949849383729714190866464737312742308154609860454952947787034706875) (70979496826501069405684800454682635880463758185339346617292256706225413177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70979496826501069405684800454682635880463758185339346617292256706225413177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (354897484132505347028424002273413179402318790926696733086461283531127065885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70979496826501069405684800454682635880463758185339346617292256706225413177 + (49174949849383729714190866464737312742308154609860454952947787034706875 : Int) * 5) * (354897484132505347028424002273413179402318790926696733086461283531127065885 : Int) = (71225371575747988054255754787006322444175298958388648892056995641398947552 : Int) * 5 * 70979496826501069405684800454682635880463758185339346617292256706225413177 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G004082P00LogY ^ 2) * q11EdgeS003G004082P00LogH3)) = N3.frac (71225371575747988054255754787006322444175298958388648892056995641398947552) (354897484132505347028424002273413179402318790926696733086461283531127065885) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (354897484132505347028424002273413179402318790926696733086461283531127065885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (354897484132505347028424002273413179402318790926696733086461283531127065885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71225371575747988054255754787006322444175298958388648892056995641398947552 : Int) * 354897484132505347028424002273413179402318790926696733086461283531127065885 = (71225371575747988054255754787006322444175298958388648892056995641398947552 : Int) * 354897484132505347028424002273413179402318790926696733086461283531127065885 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G004082P00LogY ^ 2) * q11EdgeS003G004082P00LogH3)) = q11EdgeS003G004082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P00LogY ^ 2) 2 3 q11EdgeS003G004082P00LogH3 q11EdgeS003G004082P00LogH2 q11EdgeS003G004082P00LogH3_exact hBridge32
theorem q11EdgeS003G004082P00LogH1_exact : hsum (q11EdgeS003G004082P00LogY ^ 2) 1 5 = q11EdgeS003G004082P00LogH1 := by
  have hBridge1 : q11EdgeS003G004082P00LogY = N3.frac (164268459925) (2363291715477) := rfl
  have hInt2 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164268459925 : Int) * (164268459925 : Int) * (5585147732442221521337529 : Int) = (26984126926131331005625 : Int) * 2363291715477 * 2363291715477 := rfl
  have hBridge6 : (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogY) = N3.frac (26984126926131331005625) (5585147732442221521337529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P00LogY ^ 2) = (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogY) := pow_two q11EdgeS003G004082P00LogY
  have hBridge8 : (q11EdgeS003G004082P00LogY ^ 2) = N3.frac (26984126926131331005625) (5585147732442221521337529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P00LogH1 = N3.frac (132528049476866272205584933857622206161359250606586369670857293462220879264592328917423810725469211) (396430975750422306357122665771403870526636613961060920146125737122721247672821955061781939701219633) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P00LogH2 = N3.frac (71225371575747988054255754787006322444175298958388648892056995641398947552) (354897484132505347028424002273413179402318790926696733086461283531127065885) := rfl
  have hInt19 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (354897484132505347028424002273413179402318790926696733086461283531127065885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (396430975750422306357122665771403870526636613961060920146125737122721247672821955061781939701219633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26984126926131331005625 : Int) * (71225371575747988054255754787006322444175298958388648892056995641398947552 : Int) * (396430975750422306357122665771403870526636613961060920146125737122721247672821955061781939701219633 : Int) = (384390893392170086544045267154249319147045952899396288815381087980463373651677230163164158396000 : Int) * 5585147732442221521337529 * 354897484132505347028424002273413179402318790926696733086461283531127065885 := rfl
  have hBridge23 : ((q11EdgeS003G004082P00LogY ^ 2) * q11EdgeS003G004082P00LogH2) = N3.frac (384390893392170086544045267154249319147045952899396288815381087980463373651677230163164158396000) (396430975750422306357122665771403870526636613961060920146125737122721247672821955061781939701219633) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (396430975750422306357122665771403870526636613961060920146125737122721247672821955061781939701219633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (396430975750422306357122665771403870526636613961060920146125737122721247672821955061781939701219633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 396430975750422306357122665771403870526636613961060920146125737122721247672821955061781939701219633 + (384390893392170086544045267154249319147045952899396288815381087980463373651677230163164158396000 : Int) * 3) * (396430975750422306357122665771403870526636613961060920146125737122721247672821955061781939701219633 : Int) = (132528049476866272205584933857622206161359250606586369670857293462220879264592328917423810725469211 : Int) * 3 * 396430975750422306357122665771403870526636613961060920146125737122721247672821955061781939701219633 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G004082P00LogY ^ 2) * q11EdgeS003G004082P00LogH2)) = N3.frac (132528049476866272205584933857622206161359250606586369670857293462220879264592328917423810725469211) (396430975750422306357122665771403870526636613961060920146125737122721247672821955061781939701219633) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (396430975750422306357122665771403870526636613961060920146125737122721247672821955061781939701219633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (396430975750422306357122665771403870526636613961060920146125737122721247672821955061781939701219633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (132528049476866272205584933857622206161359250606586369670857293462220879264592328917423810725469211 : Int) * 396430975750422306357122665771403870526636613961060920146125737122721247672821955061781939701219633 = (132528049476866272205584933857622206161359250606586369670857293462220879264592328917423810725469211 : Int) * 396430975750422306357122665771403870526636613961060920146125737122721247672821955061781939701219633 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G004082P00LogY ^ 2) * q11EdgeS003G004082P00LogH2)) = q11EdgeS003G004082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P00LogY ^ 2) 1 4 q11EdgeS003G004082P00LogH2 q11EdgeS003G004082P00LogH1 q11EdgeS003G004082P00LogH2_exact hBridge32
theorem q11EdgeS003G004082P00LogH0_exact : hsum (q11EdgeS003G004082P00LogY ^ 2) 0 6 = q11EdgeS003G004082P00LogH0 := by
  have hBridge1 : q11EdgeS003G004082P00LogY = N3.frac (164268459925) (2363291715477) := rfl
  have hInt2 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164268459925 : Int) * (164268459925 : Int) * (5585147732442221521337529 : Int) = (26984126926131331005625 : Int) * 2363291715477 * 2363291715477 := rfl
  have hBridge6 : (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogY) = N3.frac (26984126926131331005625) (5585147732442221521337529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P00LogY ^ 2) = (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogY) := pow_two q11EdgeS003G004082P00LogY
  have hBridge8 : (q11EdgeS003G004082P00LogY ^ 2) = N3.frac (26984126926131331005625) (5585147732442221521337529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P00LogH0 = N3.frac (2217701718990684824026300944726579199891003372127470297395281623261331669032258788230478730638765418266050154904015359818732) (2214125565282328451594365658302589403011284244237511425923102593832136979151729448083305335736202370898874183985734754506857) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P00LogH1 = N3.frac (132528049476866272205584933857622206161359250606586369670857293462220879264592328917423810725469211) (396430975750422306357122665771403870526636613961060920146125737122721247672821955061781939701219633) := rfl
  have hInt19 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (396430975750422306357122665771403870526636613961060920146125737122721247672821955061781939701219633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2214125565282328451594365658302589403011284244237511425923102593832136979151729448083305335736202370898874183985734754506857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26984126926131331005625 : Int) * (132528049476866272205584933857622206161359250606586369670857293462220879264592328917423810725469211 : Int) * (2214125565282328451594365658302589403011284244237511425923102593832136979151729448083305335736202370898874183985734754506857 : Int) = (3576153708356372431935286423989796879719127889958871472179029429194689880529340147173394902563047367175970918280605311875 : Int) * 5585147732442221521337529 * 396430975750422306357122665771403870526636613961060920146125737122721247672821955061781939701219633 := rfl
  have hBridge23 : ((q11EdgeS003G004082P00LogY ^ 2) * q11EdgeS003G004082P00LogH1) = N3.frac (3576153708356372431935286423989796879719127889958871472179029429194689880529340147173394902563047367175970918280605311875) (2214125565282328451594365658302589403011284244237511425923102593832136979151729448083305335736202370898874183985734754506857) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2214125565282328451594365658302589403011284244237511425923102593832136979151729448083305335736202370898874183985734754506857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2214125565282328451594365658302589403011284244237511425923102593832136979151729448083305335736202370898874183985734754506857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2214125565282328451594365658302589403011284244237511425923102593832136979151729448083305335736202370898874183985734754506857 + (3576153708356372431935286423989796879719127889958871472179029429194689880529340147173394902563047367175970918280605311875 : Int) * 1) * (2214125565282328451594365658302589403011284244237511425923102593832136979151729448083305335736202370898874183985734754506857 : Int) = (2217701718990684824026300944726579199891003372127470297395281623261331669032258788230478730638765418266050154904015359818732 : Int) * 1 * 2214125565282328451594365658302589403011284244237511425923102593832136979151729448083305335736202370898874183985734754506857 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G004082P00LogY ^ 2) * q11EdgeS003G004082P00LogH1)) = N3.frac (2217701718990684824026300944726579199891003372127470297395281623261331669032258788230478730638765418266050154904015359818732) (2214125565282328451594365658302589403011284244237511425923102593832136979151729448083305335736202370898874183985734754506857) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2214125565282328451594365658302589403011284244237511425923102593832136979151729448083305335736202370898874183985734754506857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2214125565282328451594365658302589403011284244237511425923102593832136979151729448083305335736202370898874183985734754506857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2217701718990684824026300944726579199891003372127470297395281623261331669032258788230478730638765418266050154904015359818732 : Int) * 2214125565282328451594365658302589403011284244237511425923102593832136979151729448083305335736202370898874183985734754506857 = (2217701718990684824026300944726579199891003372127470297395281623261331669032258788230478730638765418266050154904015359818732 : Int) * 2214125565282328451594365658302589403011284244237511425923102593832136979151729448083305335736202370898874183985734754506857 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G004082P00LogY ^ 2) * q11EdgeS003G004082P00LogH1)) = q11EdgeS003G004082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P00LogY ^ 2) 0 5 q11EdgeS003G004082P00LogH1 q11EdgeS003G004082P00LogH0 q11EdgeS003G004082P00LogH1_exact hBridge32
theorem q11EdgeS003G004082P00LogP0_exact : (q11EdgeS003G004082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G004082P00LogP0 := by
  have hBridge1 : q11EdgeS003G004082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G004082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G004082P00LogP1_exact : (q11EdgeS003G004082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G004082P00LogP1 := by
  have hBridge1 : q11EdgeS003G004082P00LogP1 = N3.frac (26984126926131331005625) (5585147732442221521337529) := rfl
  have hBridge2 : q11EdgeS003G004082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G004082P00LogY = N3.frac (164268459925) (2363291715477) := rfl
  have hInt4 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164268459925 : Int) * (164268459925 : Int) * (5585147732442221521337529 : Int) = (26984126926131331005625 : Int) * 2363291715477 * 2363291715477 := rfl
  have hBridge8 : (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogY) = N3.frac (26984126926131331005625) (5585147732442221521337529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P00LogY ^ 2) = (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogY) := pow_two q11EdgeS003G004082P00LogY
  have hBridge10 : (q11EdgeS003G004082P00LogY ^ 2) = N3.frac (26984126926131331005625) (5585147732442221521337529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (26984126926131331005625 : Int) * (5585147732442221521337529 : Int) = (26984126926131331005625 : Int) * 1 * 5585147732442221521337529 := rfl
  have hBridge15 : (q11EdgeS003G004082P00LogP0 * (q11EdgeS003G004082P00LogY ^ 2)) = N3.frac (26984126926131331005625) (5585147732442221521337529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26984126926131331005625 : Int) * 5585147732442221521337529 = (26984126926131331005625 : Int) * 5585147732442221521337529 := rfl
  have hBridge19 : (q11EdgeS003G004082P00LogP0 * (q11EdgeS003G004082P00LogY ^ 2)) = q11EdgeS003G004082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P00LogY ^ 2) 0 q11EdgeS003G004082P00LogP0 q11EdgeS003G004082P00LogP1 q11EdgeS003G004082P00LogP0_exact hBridge19
theorem q11EdgeS003G004082P00LogP2_exact : (q11EdgeS003G004082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G004082P00LogP2 := by
  have hBridge1 : q11EdgeS003G004082P00LogP2 = N3.frac (728143105965565914526225687750538473781640625) (31193875193204488878075339275602534616637143825841) := rfl
  have hBridge2 : q11EdgeS003G004082P00LogP1 = N3.frac (26984126926131331005625) (5585147732442221521337529) := rfl
  have hBridge3 : q11EdgeS003G004082P00LogY = N3.frac (164268459925) (2363291715477) := rfl
  have hInt4 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164268459925 : Int) * (164268459925 : Int) * (5585147732442221521337529 : Int) = (26984126926131331005625 : Int) * 2363291715477 * 2363291715477 := rfl
  have hBridge8 : (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogY) = N3.frac (26984126926131331005625) (5585147732442221521337529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P00LogY ^ 2) = (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogY) := pow_two q11EdgeS003G004082P00LogY
  have hBridge10 : (q11EdgeS003G004082P00LogY ^ 2) = N3.frac (26984126926131331005625) (5585147732442221521337529) := hBridge9.trans hBridge8
  have hInt11 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31193875193204488878075339275602534616637143825841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26984126926131331005625 : Int) * (26984126926131331005625 : Int) * (31193875193204488878075339275602534616637143825841 : Int) = (728143105965565914526225687750538473781640625 : Int) * 5585147732442221521337529 * 5585147732442221521337529 := rfl
  have hBridge15 : (q11EdgeS003G004082P00LogP1 * (q11EdgeS003G004082P00LogY ^ 2)) = N3.frac (728143105965565914526225687750538473781640625) (31193875193204488878075339275602534616637143825841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31193875193204488878075339275602534616637143825841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31193875193204488878075339275602534616637143825841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (728143105965565914526225687750538473781640625 : Int) * 31193875193204488878075339275602534616637143825841 = (728143105965565914526225687750538473781640625 : Int) * 31193875193204488878075339275602534616637143825841 := rfl
  have hBridge19 : (q11EdgeS003G004082P00LogP1 * (q11EdgeS003G004082P00LogY ^ 2)) = q11EdgeS003G004082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P00LogY ^ 2) 1 q11EdgeS003G004082P00LogP1 q11EdgeS003G004082P00LogP2 q11EdgeS003G004082P00LogP1_exact hBridge19
theorem q11EdgeS003G004082P00LogP3_exact : (q11EdgeS003G004082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G004082P00LogP3 := by
  have hBridge1 : q11EdgeS003G004082P00LogP3 = N3.frac (19648305991762326189340309822159125616378099295414964309943603515625) (174222401301411715813953601116039197161138315545832941696990084642553286889) := rfl
  have hBridge2 : q11EdgeS003G004082P00LogP2 = N3.frac (728143105965565914526225687750538473781640625) (31193875193204488878075339275602534616637143825841) := rfl
  have hBridge3 : q11EdgeS003G004082P00LogY = N3.frac (164268459925) (2363291715477) := rfl
  have hInt4 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164268459925 : Int) * (164268459925 : Int) * (5585147732442221521337529 : Int) = (26984126926131331005625 : Int) * 2363291715477 * 2363291715477 := rfl
  have hBridge8 : (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogY) = N3.frac (26984126926131331005625) (5585147732442221521337529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P00LogY ^ 2) = (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogY) := pow_two q11EdgeS003G004082P00LogY
  have hBridge10 : (q11EdgeS003G004082P00LogY ^ 2) = N3.frac (26984126926131331005625) (5585147732442221521337529) := hBridge9.trans hBridge8
  have hInt11 : (31193875193204488878075339275602534616637143825841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (174222401301411715813953601116039197161138315545832941696990084642553286889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (728143105965565914526225687750538473781640625 : Int) * (26984126926131331005625 : Int) * (174222401301411715813953601116039197161138315545832941696990084642553286889 : Int) = (19648305991762326189340309822159125616378099295414964309943603515625 : Int) * 31193875193204488878075339275602534616637143825841 * 5585147732442221521337529 := rfl
  have hBridge15 : (q11EdgeS003G004082P00LogP2 * (q11EdgeS003G004082P00LogY ^ 2)) = N3.frac (19648305991762326189340309822159125616378099295414964309943603515625) (174222401301411715813953601116039197161138315545832941696990084642553286889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (174222401301411715813953601116039197161138315545832941696990084642553286889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (174222401301411715813953601116039197161138315545832941696990084642553286889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19648305991762326189340309822159125616378099295414964309943603515625 : Int) * 174222401301411715813953601116039197161138315545832941696990084642553286889 = (19648305991762326189340309822159125616378099295414964309943603515625 : Int) * 174222401301411715813953601116039197161138315545832941696990084642553286889 := rfl
  have hBridge19 : (q11EdgeS003G004082P00LogP2 * (q11EdgeS003G004082P00LogY ^ 2)) = q11EdgeS003G004082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P00LogY ^ 2) 2 q11EdgeS003G004082P00LogP2 q11EdgeS003G004082P00LogP3 q11EdgeS003G004082P00LogP2_exact hBridge19
theorem q11EdgeS003G004082P00LogP4_exact : (q11EdgeS003G004082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G004082P00LogP4 := by
  have hBridge1 : q11EdgeS003G004082P00LogP4 = N3.frac (530192382765181352102898687713741670045817838670078200529971152381943201855493316650390625) (973057849569218388331119270529809500383562597904422258540490445664861244287835707878919306539357281) := rfl
  have hBridge2 : q11EdgeS003G004082P00LogP3 = N3.frac (19648305991762326189340309822159125616378099295414964309943603515625) (174222401301411715813953601116039197161138315545832941696990084642553286889) := rfl
  have hBridge3 : q11EdgeS003G004082P00LogY = N3.frac (164268459925) (2363291715477) := rfl
  have hInt4 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164268459925 : Int) * (164268459925 : Int) * (5585147732442221521337529 : Int) = (26984126926131331005625 : Int) * 2363291715477 * 2363291715477 := rfl
  have hBridge8 : (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogY) = N3.frac (26984126926131331005625) (5585147732442221521337529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P00LogY ^ 2) = (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogY) := pow_two q11EdgeS003G004082P00LogY
  have hBridge10 : (q11EdgeS003G004082P00LogY ^ 2) = N3.frac (26984126926131331005625) (5585147732442221521337529) := hBridge9.trans hBridge8
  have hInt11 : (174222401301411715813953601116039197161138315545832941696990084642553286889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (973057849569218388331119270529809500383562597904422258540490445664861244287835707878919306539357281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19648305991762326189340309822159125616378099295414964309943603515625 : Int) * (26984126926131331005625 : Int) * (973057849569218388331119270529809500383562597904422258540490445664861244287835707878919306539357281 : Int) = (530192382765181352102898687713741670045817838670078200529971152381943201855493316650390625 : Int) * 174222401301411715813953601116039197161138315545832941696990084642553286889 * 5585147732442221521337529 := rfl
  have hBridge15 : (q11EdgeS003G004082P00LogP3 * (q11EdgeS003G004082P00LogY ^ 2)) = N3.frac (530192382765181352102898687713741670045817838670078200529971152381943201855493316650390625) (973057849569218388331119270529809500383562597904422258540490445664861244287835707878919306539357281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (973057849569218388331119270529809500383562597904422258540490445664861244287835707878919306539357281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (973057849569218388331119270529809500383562597904422258540490445664861244287835707878919306539357281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (530192382765181352102898687713741670045817838670078200529971152381943201855493316650390625 : Int) * 973057849569218388331119270529809500383562597904422258540490445664861244287835707878919306539357281 = (530192382765181352102898687713741670045817838670078200529971152381943201855493316650390625 : Int) * 973057849569218388331119270529809500383562597904422258540490445664861244287835707878919306539357281 := rfl
  have hBridge19 : (q11EdgeS003G004082P00LogP3 * (q11EdgeS003G004082P00LogY ^ 2)) = q11EdgeS003G004082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P00LogY ^ 2) 3 q11EdgeS003G004082P00LogP3 q11EdgeS003G004082P00LogP4 q11EdgeS003G004082P00LogP3_exact hBridge19
theorem q11EdgeS003G004082P00LogP5_exact : (q11EdgeS003G004082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G004082P00LogP5 := by
  have hBridge1 : q11EdgeS003G004082P00LogP5 = N3.frac (14306778551803659157356181386993612872026499319806965398024527425665834108786031081630164095686631107330322265625) (5434671842056624381186170252197264898300424963128437136356706366678881676099699554386294914988860364933600269783167124698649) := rfl
  have hBridge2 : q11EdgeS003G004082P00LogP4 = N3.frac (530192382765181352102898687713741670045817838670078200529971152381943201855493316650390625) (973057849569218388331119270529809500383562597904422258540490445664861244287835707878919306539357281) := rfl
  have hBridge3 : q11EdgeS003G004082P00LogY = N3.frac (164268459925) (2363291715477) := rfl
  have hInt4 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164268459925 : Int) * (164268459925 : Int) * (5585147732442221521337529 : Int) = (26984126926131331005625 : Int) * 2363291715477 * 2363291715477 := rfl
  have hBridge8 : (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogY) = N3.frac (26984126926131331005625) (5585147732442221521337529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P00LogY ^ 2) = (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogY) := pow_two q11EdgeS003G004082P00LogY
  have hBridge10 : (q11EdgeS003G004082P00LogY ^ 2) = N3.frac (26984126926131331005625) (5585147732442221521337529) := hBridge9.trans hBridge8
  have hInt11 : (973057849569218388331119270529809500383562597904422258540490445664861244287835707878919306539357281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5434671842056624381186170252197264898300424963128437136356706366678881676099699554386294914988860364933600269783167124698649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (530192382765181352102898687713741670045817838670078200529971152381943201855493316650390625 : Int) * (26984126926131331005625 : Int) * (5434671842056624381186170252197264898300424963128437136356706366678881676099699554386294914988860364933600269783167124698649 : Int) = (14306778551803659157356181386993612872026499319806965398024527425665834108786031081630164095686631107330322265625 : Int) * 973057849569218388331119270529809500383562597904422258540490445664861244287835707878919306539357281 * 5585147732442221521337529 := rfl
  have hBridge15 : (q11EdgeS003G004082P00LogP4 * (q11EdgeS003G004082P00LogY ^ 2)) = N3.frac (14306778551803659157356181386993612872026499319806965398024527425665834108786031081630164095686631107330322265625) (5434671842056624381186170252197264898300424963128437136356706366678881676099699554386294914988860364933600269783167124698649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5434671842056624381186170252197264898300424963128437136356706366678881676099699554386294914988860364933600269783167124698649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5434671842056624381186170252197264898300424963128437136356706366678881676099699554386294914988860364933600269783167124698649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14306778551803659157356181386993612872026499319806965398024527425665834108786031081630164095686631107330322265625 : Int) * 5434671842056624381186170252197264898300424963128437136356706366678881676099699554386294914988860364933600269783167124698649 = (14306778551803659157356181386993612872026499319806965398024527425665834108786031081630164095686631107330322265625 : Int) * 5434671842056624381186170252197264898300424963128437136356706366678881676099699554386294914988860364933600269783167124698649 := rfl
  have hBridge19 : (q11EdgeS003G004082P00LogP4 * (q11EdgeS003G004082P00LogY ^ 2)) = q11EdgeS003G004082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P00LogY ^ 2) 4 q11EdgeS003G004082P00LogP4 q11EdgeS003G004082P00LogP5 q11EdgeS003G004082P00LogP4_exact hBridge19
theorem q11EdgeS003G004082P00LogP6_exact : (q11EdgeS003G004082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G004082P00LogP6 := by
  have hBridge1 : q11EdgeS003G004082P00LogP6 = N3.frac (386055928345923328547803960852004702707934230955059004706502584961937037228370440911200710058119058836561639012302985250949859619140625) (30353445115230146728122353807976784427194844071873189162826703833018841711785057088684620434169151322226981142372870823712816317355143843857539298321) := rfl
  have hBridge2 : q11EdgeS003G004082P00LogP5 = N3.frac (14306778551803659157356181386993612872026499319806965398024527425665834108786031081630164095686631107330322265625) (5434671842056624381186170252197264898300424963128437136356706366678881676099699554386294914988860364933600269783167124698649) := rfl
  have hBridge3 : q11EdgeS003G004082P00LogY = N3.frac (164268459925) (2363291715477) := rfl
  have hInt4 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164268459925 : Int) * (164268459925 : Int) * (5585147732442221521337529 : Int) = (26984126926131331005625 : Int) * 2363291715477 * 2363291715477 := rfl
  have hBridge8 : (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogY) = N3.frac (26984126926131331005625) (5585147732442221521337529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P00LogY ^ 2) = (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogY) := pow_two q11EdgeS003G004082P00LogY
  have hBridge10 : (q11EdgeS003G004082P00LogY ^ 2) = N3.frac (26984126926131331005625) (5585147732442221521337529) := hBridge9.trans hBridge8
  have hInt11 : (5434671842056624381186170252197264898300424963128437136356706366678881676099699554386294914988860364933600269783167124698649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30353445115230146728122353807976784427194844071873189162826703833018841711785057088684620434169151322226981142372870823712816317355143843857539298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14306778551803659157356181386993612872026499319806965398024527425665834108786031081630164095686631107330322265625 : Int) * (26984126926131331005625 : Int) * (30353445115230146728122353807976784427194844071873189162826703833018841711785057088684620434169151322226981142372870823712816317355143843857539298321 : Int) = (386055928345923328547803960852004702707934230955059004706502584961937037228370440911200710058119058836561639012302985250949859619140625 : Int) * 5434671842056624381186170252197264898300424963128437136356706366678881676099699554386294914988860364933600269783167124698649 * 5585147732442221521337529 := rfl
  have hBridge15 : (q11EdgeS003G004082P00LogP5 * (q11EdgeS003G004082P00LogY ^ 2)) = N3.frac (386055928345923328547803960852004702707934230955059004706502584961937037228370440911200710058119058836561639012302985250949859619140625) (30353445115230146728122353807976784427194844071873189162826703833018841711785057088684620434169151322226981142372870823712816317355143843857539298321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30353445115230146728122353807976784427194844071873189162826703833018841711785057088684620434169151322226981142372870823712816317355143843857539298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30353445115230146728122353807976784427194844071873189162826703833018841711785057088684620434169151322226981142372870823712816317355143843857539298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (386055928345923328547803960852004702707934230955059004706502584961937037228370440911200710058119058836561639012302985250949859619140625 : Int) * 30353445115230146728122353807976784427194844071873189162826703833018841711785057088684620434169151322226981142372870823712816317355143843857539298321 = (386055928345923328547803960852004702707934230955059004706502584961937037228370440911200710058119058836561639012302985250949859619140625 : Int) * 30353445115230146728122353807976784427194844071873189162826703833018841711785057088684620434169151322226981142372870823712816317355143843857539298321 := rfl
  have hBridge19 : (q11EdgeS003G004082P00LogP5 * (q11EdgeS003G004082P00LogY ^ 2)) = q11EdgeS003G004082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P00LogY ^ 2) 5 q11EdgeS003G004082P00LogP5 q11EdgeS003G004082P00LogP6 q11EdgeS003G004082P00LogP5_exact hBridge19
def q11EdgeS003G004082P00LogPositive : QI := ⟨((1677344080197 : Rat) / 1099511627776), ((1677344080199 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G004082P00LogPositive_exact : logPos q11EdgeS003G004082P00LogArgument q11EdgeS003G004082P00LogK = q11EdgeS003G004082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G004082P00LogArgument q11EdgeS003G004082P00LogK q11EdgeS003G004082P00LogDown q11EdgeS003G004082P00LogUp q11EdgeS003G004082P00LogY q11EdgeS003G004082P00LogH0 q11EdgeS003G004082P00LogP6 q11EdgeS003G004082P00LogPositive
    q11EdgeS003G004082P00LogDown_exact q11EdgeS003G004082P00LogUp_exact q11EdgeS003G004082P00LogY_exact q11EdgeS003G004082P00LogH0_exact q11EdgeS003G004082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P00LogDown = N3.frac (1263780087701) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G004082P00LogUp = N3.frac (631890043851) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G004082P00LogY = N3.frac (164268459925) (2363291715477) := rfl
  have hBridge7 : q11EdgeS003G004082P00LogH0 = N3.frac (2217701718990684824026300944726579199891003372127470297395281623261331669032258788230478730638765418266050154904015359818732) (2214125565282328451594365658302589403011284244237511425923102593832136979151729448083305335736202370898874183985734754506857) := rfl
  have hBridge8 : q11EdgeS003G004082P00LogP6 = N3.frac (386055928345923328547803960852004702707934230955059004706502584961937037228370440911200710058119058836561639012302985250949859619140625) (30353445115230146728122353807976784427194844071873189162826703833018841711785057088684620434169151322226981142372870823712816317355143843857539298321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1263780087701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1263780087700 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G004082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2363291715477 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2363291715476 rfl
  have hInt15 : (0 : Int) * 2363291715477 ≤ (164268459925 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164268459925 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G004082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2214125565282328451594365658302589403011284244237511425923102593832136979151729448083305335736202370898874183985734754506857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5232624605457556360201413572357542918193699251152929829603197537263819360832339271632173076496397133854834992759635609274809536689525789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (164268459925 : Int) * (2217701718990684824026300944726579199891003372127470297395281623261331669032258788230478730638765418266050154904015359818732 : Int) * (5232624605457556360201413572357542918193699251152929829603197537263819360832339271632173076496397133854834992759635609274809536689525789 : Int) = (364298445951624921463870093884807715379633851802361216539304651214793009076558966286667457027498906761912522858890289355967832806315100 : Int) * 2363291715477 * 2214125565282328451594365658302589403011284244237511425923102593832136979151729448083305335736202370898874183985734754506857 := rfl
  have hBridge21 : (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogH0) = N3.frac (364298445951624921463870093884807715379633851802361216539304651214793009076558966286667457027498906761912522858890289355967832806315100) (5232624605457556360201413572357542918193699251152929829603197537263819360832339271632173076496397133854834992759635609274809536689525789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5232624605457556360201413572357542918193699251152929829603197537263819360832339271632173076496397133854834992759635609274809536689525789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5232624605457556360201413572357542918193699251152929829603197537263819360832339271632173076496397133854834992759635609274809536689525789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (364298445951624921463870093884807715379633851802361216539304651214793009076558966286667457027498906761912522858890289355967832806315100 : Int) * (5232624605457556360201413572357542918193699251152929829603197537263819360832339271632173076496397133854834992759635609274809536689525789 : Int) = (728596891903249842927740187769615430759267703604722433078609302429586018153117932573334914054997813523825045717780578711935665612630200 : Int) * 1 * 5232624605457556360201413572357542918193699251152929829603197537263819360832339271632173076496397133854834992759635609274809536689525789 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogH0)) = N3.frac (728596891903249842927740187769615430759267703604722433078609302429586018153117932573334914054997813523825045717780578711935665612630200) (5232624605457556360201413572357542918193699251152929829603197537263819360832339271632173076496397133854834992759635609274809536689525789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (30353445115230146728122353807976784427194844071873189162826703833018841711785057088684620434169151322226981142372870823712816317355143843857539298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (71734045377009219400770696250004598315535521857546713101419646380000509784708030775011855951294222175499005063933311063357583725033235542200179877528978955814117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (164268459925 : Int) * (386055928345923328547803960852004702707934230955059004706502584961937037228370440911200710058119058836561639012302985250949859619140625 : Int) * (71734045377009219400770696250004598315535521857546713101419646380000509784708030775011855951294222175499005063933311063357583725033235542200179877528978955814117 : Int) = (63416812794300977832677543389973803362689833197176804590640506264728861850321802845876154323813675037372442722884809514653523083031177520751953125 : Int) * 2363291715477 * 30353445115230146728122353807976784427194844071873189162826703833018841711785057088684620434169151322226981142372870823712816317355143843857539298321 := rfl
  have hBridge31 : (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogP6) = N3.frac (63416812794300977832677543389973803362689833197176804590640506264728861850321802845876154323813675037372442722884809514653523083031177520751953125) (71734045377009219400770696250004598315535521857546713101419646380000509784708030775011855951294222175499005063933311063357583725033235542200179877528978955814117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2363291715477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (164268459925 : Int) * (164268459925 : Int) * (5585147732442221521337529 : Int) = (26984126926131331005625 : Int) * 2363291715477 * 2363291715477 := rfl
  have hBridge36 : (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogY) = N3.frac (26984126926131331005625) (5585147732442221521337529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G004082P00LogY ^ 2) = (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogY) := pow_two q11EdgeS003G004082P00LogY
  have hBridge38 : (q11EdgeS003G004082P00LogY ^ 2) = N3.frac (26984126926131331005625) (5585147732442221521337529) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5585147732442221521337529 - (26984126926131331005625 : Int) * 1) * (5585147732442221521337529 : Int) = (5558163605516090190331904 : Int) * 1 * 5585147732442221521337529 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G004082P00LogY ^ 2)) = N3.frac (5558163605516090190331904) (5585147732442221521337529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (71734045377009219400770696250004598315535521857546713101419646380000509784708030775011855951294222175499005063933311063357583725033235542200179877528978955814117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5585147732442221521337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (71387468942847169979635596957319944177598162104217420217626066573322651799835026115792974865472088569489386097865251774214965008755375448783714250258943408340992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5558163605516090190331904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (63416812794300977832677543389973803362689833197176804590640506264728861850321802845876154323813675037372442722884809514653523083031177520751953125 : Int) * 5585147732442221521337529 * (71387468942847169979635596957319944177598162104217420217626066573322651799835026115792974865472088569489386097865251774214965008755375448783714250258943408340992 : Int) = (63416812794300977832677543389973803362689833197176804590640506264728861850321802845876154323813675037372442722884809514653523083031177520751953125 : Int) * 71734045377009219400770696250004598315535521857546713101419646380000509784708030775011855951294222175499005063933311063357583725033235542200179877528978955814117 * (5558163605516090190331904 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogP6) / ((1 : Rat) - (q11EdgeS003G004082P00LogY ^ 2))) = N3.frac (63416812794300977832677543389973803362689833197176804590640506264728861850321802845876154323813675037372442722884809514653523083031177520751953125) (71387468942847169979635596957319944177598162104217420217626066573322651799835026115792974865472088569489386097865251774214965008755375448783714250258943408340992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (71387468942847169979635596957319944177598162104217420217626066573322651799835026115792974865472088569489386097865251774214965008755375448783714250258943408340992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (35693734471423584989817798478659972088799081052108710108813033286661325899917513057896487432736044284744693048932625887107482504377687724391857125129471704170496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (63416812794300977832677543389973803362689833197176804590640506264728861850321802845876154323813675037372442722884809514653523083031177520751953125 : Int) * (35693734471423584989817798478659972088799081052108710108813033286661325899917513057896487432736044284744693048932625887107482504377687724391857125129471704170496 : Int) = (63416812794300977832677543389973803362689833197176804590640506264728861850321802845876154323813675037372442722884809514653523083031177520751953125 : Int) * 1 * 71387468942847169979635596957319944177598162104217420217626066573322651799835026115792974865472088569489386097865251774214965008755375448783714250258943408340992 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogP6) / ((1 : Rat) - (q11EdgeS003G004082P00LogY ^ 2)))) = N3.frac (63416812794300977832677543389973803362689833197176804590640506264728861850321802845876154323813675037372442722884809514653523083031177520751953125) (35693734471423584989817798478659972088799081052108710108813033286661325899917513057896487432736044284744693048932625887107482504377687724391857125129471704170496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G004082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G004082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G004082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G004082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((631890043851 : Int) * 1099511627776 - (1263780087701 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G004082P00LogUp - q11EdgeS003G004082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1263780087701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1263780087701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1263780087701 : Int) = (1 : Int) * 1099511627776 * (1263780087701 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G004082P00LogUp - q11EdgeS003G004082P00LogDown) / q11EdgeS003G004082P00LogDown) = N3.frac (1) (1263780087701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5232624605457556360201413572357542918193699251152929829603197537263819360832339271632173076496397133854834992759635609274809536689525789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (35693734471423584989817798478659972088799081052108710108813033286661325899917513057896487432736044284744693048932625887107482504377687724391857125129471704170496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (392631079185659434887995783265259692976789891573195811196943366153274584899092643636861361760096487132191623538258884758182307548154564968310428376424188745875456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((728596891903249842927740187769615430759267703604722433078609302429586018153117932573334914054997813523825045717780578711935665612630200 : Int) * 35693734471423584989817798478659972088799081052108710108813033286661325899917513057896487432736044284744693048932625887107482504377687724391857125129471704170496 - (63416812794300977832677543389973803362689833197176804590640506264728861850321802845876154323813675037372442722884809514653523083031177520751953125 : Int) * 5232624605457556360201413572357542918193699251152929829603197537263819360832339271632173076496397133854834992759635609274809536689525789) * (392631079185659434887995783265259692976789891573195811196943366153274584899092643636861361760096487132191623538258884758182307548154564968310428376424188745875456 : Int) = (54670419823527888666866202396930667456462820360417978286463394282967422534635600916084294891872807668103722022936655269318355167640055646521513756989909316176425 : Int) * 5232624605457556360201413572357542918193699251152929829603197537263819360832339271632173076496397133854834992759635609274809536689525789 * 35693734471423584989817798478659972088799081052108710108813033286661325899917513057896487432736044284744693048932625887107482504377687724391857125129471704170496 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogP6) / ((1 : Rat) - (q11EdgeS003G004082P00LogY ^ 2))))) = N3.frac (54670419823527888666866202396930667456462820360417978286463394282967422534635600916084294891872807668103722022936655269318355167640055646521513756989909316176425) (392631079185659434887995783265259692976789891573195811196943366153274584899092643636861361760096487132191623538258884758182307548154564968310428376424188745875456) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G004082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (392631079185659434887995783265259692976789891573195811196943366153274584899092643636861361760096487132191623538258884758182307548154564968310428376424188745875456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (187221088021115987247465030319814535606760926996801286314460452152859966706796953028135949020431750837417423028115694407550004743649752124934400737964720128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((54670419823527888666866202396930667456462820360417978286463394282967422534635600916084294891872807668103722022936655269318355167640055646521513756989909316176425 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 392631079185659434887995783265259692976789891573195811196943366153274584899092643636861361760096487132191623538258884758182307548154564968310428376424188745875456) * (187221088021115987247465030319814535606760926996801286314460452152859966706796953028135949020431750837417423028115694407550004743649752124934400737964720128000000000000000000000 : Int) = (285612426232826623142038054350104756815162885997221438311153817572149471131434739535104952301691028418661090181011098230556657362066093595236189060904475391411000035254022018877 : Int) * 392631079185659434887995783265259692976789891573195811196943366153274584899092643636861361760096487132191623538258884758182307548154564968310428376424188745875456 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogP6) / ((1 : Rat) - (q11EdgeS003G004082P00LogY ^ 2))))) + ((q11EdgeS003G004082P00LogK : Rat) * L2.lo)) = N3.frac (285612426232826623142038054350104756815162885997221438311153817572149471131434739535104952301691028418661090181011098230556657362066093595236189060904475391411000035254022018877) (187221088021115987247465030319814535606760926996801286314460452152859966706796953028135949020431750837417423028115694407550004743649752124934400737964720128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5232624605457556360201413572357542918193699251152929829603197537263819360832339271632173076496397133854834992759635609274809536689525789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (35693734471423584989817798478659972088799081052108710108813033286661325899917513057896487432736044284744693048932625887107482504377687724391857125129471704170496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (392631079185659434887995783265259692976789891573195811196943366153274584899092643636861361760096487132191623538258884758182307548154564968310428376424188745875456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((728596891903249842927740187769615430759267703604722433078609302429586018153117932573334914054997813523825045717780578711935665612630200 : Int) * 35693734471423584989817798478659972088799081052108710108813033286661325899917513057896487432736044284744693048932625887107482504377687724391857125129471704170496 + (63416812794300977832677543389973803362689833197176804590640506264728861850321802845876154323813675037372442722884809514653523083031177520751953125 : Int) * 5232624605457556360201413572357542918193699251152929829603197537263819360832339271632173076496397133854834992759635609274809536689525789) * (392631079185659434887995783265259692976789891573195811196943366153274584899092643636861361760096487132191623538258884758182307548154564968310428376424188745875456 : Int) = (54670419823529283836747677018442986362417399784091957462793732172668416625773424951045001971535416943498845923787477463058258633449378024029340442895365859145175 : Int) * 5232624605457556360201413572357542918193699251152929829603197537263819360832339271632173076496397133854834992759635609274809536689525789 * 35693734471423584989817798478659972088799081052108710108813033286661325899917513057896487432736044284744693048932625887107482504377687724391857125129471704170496 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogP6) / ((1 : Rat) - (q11EdgeS003G004082P00LogY ^ 2))))) = N3.frac (54670419823529283836747677018442986362417399784091957462793732172668416625773424951045001971535416943498845923787477463058258633449378024029340442895365859145175) (392631079185659434887995783265259692976789891573195811196943366153274584899092643636861361760096487132191623538258884758182307548154564968310428376424188745875456) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (392631079185659434887995783265259692976789891573195811196943366153274584899092643636861361760096487132191623538258884758182307548154564968310428376424188745875456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1263780087701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (392631079185659434887995783265259692976789891573195811196943366153274584899092643636861361760096487132191623538258884758182307548154564968310428376424188745875456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((54670419823529283836747677018442986362417399784091957462793732172668416625773424951045001971535416943498845923787477463058258633449378024029340442895365859145175 : Int) * 1263780087701 + (1 : Int) * 392631079185659434887995783265259692976789891573195811196943366153274584899092643636861361760096487132191623538258884758182307548154564968310428376424188745875456) * (392631079185659434887995783265259692976789891573195811196943366153274584899092643636861361760096487132191623538258884758182307548154564968310428376424188745875456 : Int) = (54670419823839963743011995947054739535505986927372123978136048279237976599737481438944299791077222708841064554288257274409418368094745429285625363203383577769431 : Int) * 392631079185659434887995783265259692976789891573195811196943366153274584899092643636861361760096487132191623538258884758182307548154564968310428376424188745875456 * 1263780087701 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogP6) / ((1 : Rat) - (q11EdgeS003G004082P00LogY ^ 2))))) + ((q11EdgeS003G004082P00LogUp - q11EdgeS003G004082P00LogDown) / q11EdgeS003G004082P00LogDown)) = N3.frac (54670419823839963743011995947054739535505986927372123978136048279237976599737481438944299791077222708841064554288257274409418368094745429285625363203383577769431) (392631079185659434887995783265259692976789891573195811196943366153274584899092643636861361760096487132191623538258884758182307548154564968310428376424188745875456) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G004082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (392631079185659434887995783265259692976789891573195811196943366153274584899092643636861361760096487132191623538258884758182307548154564968310428376424188745875456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (187221088021115987247465030319814535606760926996801286314460452152859966706796953028135949020431750837417423028115694407550004743649752124934400737964720128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((54670419823839963743011995947054739535505986927372123978136048279237976599737481438944299791077222708841064554288257274409418368094745429285625363203383577769431 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 392631079185659434887995783265259692976789891573195811196943366153274584899092643636861361760096487132191623538258884758182307548154564968310428376424188745875456) * (187221088021115987247465030319814535606760926996801286314460452152859966706796953028135949020431750837417423028115694407550004743649752124934400737964720128000000000000000000000 : Int) = (285612426232975432134867880566084996182084863104023742139215032867663075146544644422860610484313270548945907521323958232767010473109645780428524295217383273877138329832978802883 : Int) * 392631079185659434887995783265259692976789891573195811196943366153274584899092643636861361760096487132191623538258884758182307548154564968310428376424188745875456 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogP6) / ((1 : Rat) - (q11EdgeS003G004082P00LogY ^ 2))))) + ((q11EdgeS003G004082P00LogUp - q11EdgeS003G004082P00LogDown) / q11EdgeS003G004082P00LogDown)) + ((q11EdgeS003G004082P00LogK : Rat) * L2.hi)) = N3.frac (285612426232975432134867880566084996182084863104023742139215032867663075146544644422860610484313270548945907521323958232767010473109645780428524295217383273877138329832978802883) (187221088021115987247465030319814535606760926996801286314460452152859966706796953028135949020431750837417423028115694407550004743649752124934400737964720128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (187221088021115987247465030319814535606760926996801286314460452152859966706796953028135949020431750837417423028115694407550004743649752124934400737964720128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1677344080197 : Int) * 187221088021115987247465030319814535606760926996801286314460452152859966706796953028135949020431750837417423028115694407550004743649752124934400737964720128000000000000000000000 ≤ (285612426232826623142038054350104756815162885997221438311153817572149471131434739535104952301691028418661090181011098230556657362066093595236189060904475391411000035254022018877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47553433440759690907609991007261953458141496305591118798988028144952543536920329085362225815318559361477194868884119738604508670571678753133039516951272978143135626396069527552 rfl
  have hInt114 : (285612426232826623142038054350104756815162885997221438311153817572149471131434739535104952301691028418661090181011098230556657362066093595236189060904475391411000035254022018877 : Int) * 1099511627776 < ((1677344080197 : Int)+1) * 187221088021115987247465030319814535606760926996801286314460452152859966706796953028135949020431750837417423028115694407550004743649752124934400737964720128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139667654580356296339855039312552582148619430691210167515472424007907423169876623942773723205113191475940228159231574668945496073078073371801361221013447149856864373603930472447 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogP6) / ((1 : Rat) - (q11EdgeS003G004082P00LogY ^ 2))))) + ((q11EdgeS003G004082P00LogK : Rat) * L2.lo))) = N3.frac (1677344080197) 1099511627776 := root129_rdn_cert (1677344080197 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (187221088021115987247465030319814535606760926996801286314460452152859966706796953028135949020431750837417423028115694407550004743649752124934400737964720128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1677344080199 : Int)-1) * 187221088021115987247465030319814535606760926996801286314460452152859966706796953028135949020431750837417423028115694407550004743649752124934400737964720128000000000000000000000 < (285612426232975432134867880566084996182084863104023742139215032867663075146544644422860610484313270548945907521323958232767010473109645780428524295217383273877138329832978802883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23949563353673038955776490461946197339788653527292688227479196597873399506885675786461597567152188870283417977076732414296249096948243746262353557271558323380505764791171678207 rfl
  have hInt118 : (285612426232975432134867880566084996182084863104023742139215032867663075146544644422860610484313270548945907521323958232767010473109645780428524295217383273877138329832978802883 : Int) * 1099511627776 ≤ (1677344080199 : Int) * 187221088021115987247465030319814535606760926996801286314460452152859966706796953028135949020431750837417423028115694407550004743649752124934400737964720128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 163271524667442948291688539857868338266972273469508598086981255554986567199911277241674351453279561967134005051038961993253755646701508378672047180693161804619494235208828321792 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogP6) / ((1 : Rat) - (q11EdgeS003G004082P00LogY ^ 2))))) + ((q11EdgeS003G004082P00LogUp - q11EdgeS003G004082P00LogDown) / q11EdgeS003G004082P00LogDown)) + ((q11EdgeS003G004082P00LogK : Rat) * L2.hi))) = N3.frac (1677344080199) 1099511627776 := root129_rup_cert (1677344080199 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G004082P00LogPositive.lo = N3.frac (1677344080197) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G004082P00LogPositive.hi = N3.frac (1677344080199) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1677344080197 : Int) * 1099511627776 = (1677344080197 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogP6) / ((1 : Rat) - (q11EdgeS003G004082P00LogY ^ 2))))) + ((q11EdgeS003G004082P00LogK : Rat) * L2.lo))) = q11EdgeS003G004082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1677344080199 : Int) * 1099511627776 = (1677344080199 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G004082P00LogY * q11EdgeS003G004082P00LogP6) / ((1 : Rat) - (q11EdgeS003G004082P00LogY ^ 2))))) + ((q11EdgeS003G004082P00LogUp - q11EdgeS003G004082P00LogDown) / q11EdgeS003G004082P00LogDown)) + ((q11EdgeS003G004082P00LogK : Rat) * L2.hi))) = q11EdgeS003G004082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G004082P00LogValue : QI := ⟨((1677344080197 : Rat) / 1099511627776), ((1677344080199 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G004082P00LogValue_exact : logI q11EdgeS003G004082P00LogArgument = q11EdgeS003G004082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G004082P00LogArgument q11EdgeS003G004082P00LogK q11EdgeS003G004082P00LogPositive q11EdgeS003G004082P00LogValue q11EdgeS003G004082P00LogK_exact q11EdgeS003G004082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P00LogArgument = N3.frac (7316171964748987639386760826963210636690481) (1591300619533030512853638941169162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1591300619533030512853638941169162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1591300619533030512853638941169162024999999 rfl
  have hInt7 : (0 : Int) * 1591300619533030512853638941169162025000000 < (7316171964748987639386760826963210636690481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7316171964748987639386760826963210636690480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G004082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G004082P00LogPositive.lo = N3.frac (1677344080197) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G004082P00LogPositive.hi = N3.frac (1677344080199) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G004082P00LogValue.lo = N3.frac (1677344080197) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G004082P00LogValue.hi = N3.frac (1677344080199) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1677344080197 : Int) * 1099511627776 = (1677344080197 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G004082P00LogPositive.lo = q11EdgeS003G004082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1677344080199 : Int) * 1099511627776 = (1677344080199 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G004082P00LogPositive.hi = q11EdgeS003G004082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G004082P00AtanMagnitude : Rat := ((896970216149006132397 : Rat) / 91391615725000000000)
def q11EdgeS003G004082P00AtanReduced : Rat := ((91391615725000000000 : Rat) / 896970216149006132397)
def q11EdgeS003G004082P00AtanRatio : Rat := ((91391615725000000000 : Rat) / 896970216149006132397)
def q11EdgeS003G004082P00AtanDown : Rat := ((56014203349 : Rat) / 549755813888)
def q11EdgeS003G004082P00AtanUp : Rat := ((112028406699 : Rat) / 1099511627776)
def q11EdgeS003G004082P00AtanIndex : Nat := 0
theorem q11EdgeS003G004082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G004082P00AtanArgument = q11EdgeS003G004082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G004082P00AtanArgument = N3.frac (896970216149006132397) (91391615725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (91391615725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91391615724999999999 rfl
  have hInt5 : (0 : Int) * 91391615725000000000 ≤ (896970216149006132397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 896970216149006132397 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G004082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G004082P00AtanMagnitude = N3.frac (896970216149006132397) (91391615725000000000) := rfl
  have hInt8 : (91391615725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91391615725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (896970216149006132397 : Int) * 91391615725000000000 = (896970216149006132397 : Int) * 91391615725000000000 := rfl
  have hBridge11 : q11EdgeS003G004082P00AtanArgument = q11EdgeS003G004082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G004082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G004082P00AtanMagnitude = q11EdgeS003G004082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G004082P00AtanMagnitude = N3.frac (896970216149006132397) (91391615725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (91391615725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91391615724999999999 rfl
  have hInt5 : (1 : Int) * 91391615725000000000 < (896970216149006132397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 805578600424006132396 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G004082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (91391615725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (896970216149006132397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (896970216149006132397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 91391615725000000000 * (896970216149006132397 : Int) = (91391615725000000000 : Int) * 1 * (896970216149006132397 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G004082P00AtanMagnitude) = N3.frac (91391615725000000000) (896970216149006132397) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G004082P00AtanReduced = N3.frac (91391615725000000000) (896970216149006132397) := rfl
  have hInt14 : (896970216149006132397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (896970216149006132397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (91391615725000000000 : Int) * 896970216149006132397 = (91391615725000000000 : Int) * 896970216149006132397 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G004082P00AtanMagnitude) = q11EdgeS003G004082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G004082P00AtanIndex_exact : atIdx q11EdgeS003G004082P00AtanReduced = q11EdgeS003G004082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G004082P00AtanReduced = N3.frac (91391615725000000000) (896970216149006132397) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (896970216149006132397 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 896970216149006132396 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (91391615725000000000 : Int) * 8 < (1 : Int) * 896970216149006132397 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165837290349006132396 rfl
  have hBridge13 : q11EdgeS003G004082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G004082P00AtanIndex]
theorem q11EdgeS003G004082P00AtanRatio_exact : (q11EdgeS003G004082P00AtanReduced - (q11EdgeS003G004082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G004082P00AtanReduced * ((q11EdgeS003G004082P00AtanIndex : Rat) / 4)) = q11EdgeS003G004082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G004082P00AtanReduced = N3.frac (91391615725000000000) (896970216149006132397) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G004082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G004082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G004082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G004082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (896970216149006132397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (896970216149006132397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((91391615725000000000 : Int) * 1 - (0 : Int) * 896970216149006132397) * (896970216149006132397 : Int) = (91391615725000000000 : Int) * 896970216149006132397 * 1 := rfl
  have hBridge16 : (q11EdgeS003G004082P00AtanReduced - ((q11EdgeS003G004082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (91391615725000000000) (896970216149006132397) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (896970216149006132397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91391615725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 896970216149006132397 * 1 := rfl
  have hBridge22 : (q11EdgeS003G004082P00AtanReduced * ((q11EdgeS003G004082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G004082P00AtanReduced * ((q11EdgeS003G004082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (896970216149006132397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (896970216149006132397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (91391615725000000000 : Int) * 1 * (896970216149006132397 : Int) = (91391615725000000000 : Int) * 896970216149006132397 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G004082P00AtanReduced - ((q11EdgeS003G004082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G004082P00AtanReduced * ((q11EdgeS003G004082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (91391615725000000000) (896970216149006132397) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G004082P00AtanRatio = N3.frac (91391615725000000000) (896970216149006132397) := rfl
  have hInt35 : (896970216149006132397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (896970216149006132397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (91391615725000000000 : Int) * 896970216149006132397 = (91391615725000000000 : Int) * 896970216149006132397 := rfl
  have hBridge38 : ((q11EdgeS003G004082P00AtanReduced - ((q11EdgeS003G004082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G004082P00AtanReduced * ((q11EdgeS003G004082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G004082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G004082P00AtanDown_exact : rdn q11EdgeS003G004082P00AtanRatio = q11EdgeS003G004082P00AtanDown := by
  have hBridge1 : q11EdgeS003G004082P00AtanRatio = N3.frac (91391615725000000000) (896970216149006132397) := rfl
  have hInt2 : 0 < (896970216149006132397 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (112028406698 : Int) * 896970216149006132397 ≤ (91391615725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139602008932850404894 rfl
  have hInt4 : (91391615725000000000 : Int) * 1099511627776 < ((112028406698 : Int)+1) * 896970216149006132397 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 757368207216155727502 rfl
  have hBridge5 : (rdn q11EdgeS003G004082P00AtanRatio) = N3.frac (112028406698) 1099511627776 := root129_rdn_cert (112028406698 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G004082P00AtanDown = N3.frac (56014203349) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (112028406698 : Int) * 549755813888 = (56014203349 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G004082P00AtanRatio) = q11EdgeS003G004082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G004082P00AtanUp_exact : rup q11EdgeS003G004082P00AtanRatio = q11EdgeS003G004082P00AtanUp := by
  have hBridge1 : q11EdgeS003G004082P00AtanRatio = N3.frac (91391615725000000000) (896970216149006132397) := rfl
  have hInt2 : 0 < (896970216149006132397 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((112028406699 : Int)-1) * 896970216149006132397 < (91391615725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139602008932850404893 rfl
  have hInt4 : (91391615725000000000 : Int) * 1099511627776 ≤ (112028406699 : Int) * 896970216149006132397 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 757368207216155727503 rfl
  have hBridge5 : (rup q11EdgeS003G004082P00AtanRatio) = N3.frac (112028406699) 1099511627776 := root129_rup_cert (112028406699 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G004082P00AtanUp = N3.frac (112028406699) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (112028406699 : Int) * 1099511627776 = (112028406699 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G004082P00AtanRatio) = q11EdgeS003G004082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G004082P00AtanH0 : Rat := ((8707738970915128856024408269471859950696835417318379751550523750776027364768317636952146434215567959332337837513549924797 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G004082P00AtanH1 : Rat := ((9577387052450360021676287201996804123849180212523633793913566347788093590915024664599734612975963 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G004082P00AtanH2 : Rat := ((18990909813000961081766236869050770375458260331634513939275773867813786317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G004082P00AtanH3 : Rat := ((8970644124236672189323281300133134075788581796239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G004082P00AtanH4 : Rat := ((3296307685148822125099775 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G004082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G004082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G004082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G004082P00AtanP1 : Rat := ((3137590976823122815801 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G004082P00AtanP2 : Rat := ((9844477137841878014671386793444166975271601 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G004082P00AtanP3 : Rat := ((30887942639234198315514714652250261748574757534236949351869367401 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G004082P00AtanP4 : Rat := ((96913730117491414504859594303876722305175408072235999652326333300653109014227717103201 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G004082P00AtanP5 : Rat := ((304075645146912384332010682904547089182733786578779754179116362015320398235960362196200452187582854030479001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G004082P00AtanP6 : Rat := ((954065000484622092592592708729307764159216477134579372043597958687743312465957356417666446817239770686428811552650813179921494801 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G004082P00AtanH6_exact : hsum (-q11EdgeS003G004082P00AtanDown ^ 2) 6 0 = q11EdgeS003G004082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G004082P00AtanDown = N3.frac (56014203349) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56014203349 : Int) * (56014203349 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3137590976823122815801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanDown) = N3.frac (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P00AtanDown ^ 2) = (q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanDown) := pow_two q11EdgeS003G004082P00AtanDown
  have hBridge8 : (q11EdgeS003G004082P00AtanDown ^ 2) = N3.frac (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P00AtanDown ^ 2)) = N3.frac (-3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G004082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G004082P00AtanH5_exact : hsum (-q11EdgeS003G004082P00AtanDown ^ 2) 5 1 = q11EdgeS003G004082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G004082P00AtanDown = N3.frac (56014203349) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56014203349 : Int) * (56014203349 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3137590976823122815801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanDown) = N3.frac (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P00AtanDown ^ 2) = (q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanDown) := pow_two q11EdgeS003G004082P00AtanDown
  have hBridge8 : (q11EdgeS003G004082P00AtanDown ^ 2) = N3.frac (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P00AtanDown ^ 2)) = N3.frac (-3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3137590976823122815801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P00AtanDown ^ 2)) * q11EdgeS003G004082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G004082P00AtanDown ^ 2)) * q11EdgeS003G004082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G004082P00AtanDown ^ 2)) * q11EdgeS003G004082P00AtanH6)) = q11EdgeS003G004082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P00AtanDown ^ 2) 5 0 q11EdgeS003G004082P00AtanH6 q11EdgeS003G004082P00AtanH5 q11EdgeS003G004082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a9677ce30dbee826 : q11EdgeS003G004082P00AtanH4 = N3.frac (3296307685148822125099775) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G004082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P00AtanH4_exact : hsum (-q11EdgeS003G004082P00AtanDown ^ 2) 4 2 = q11EdgeS003G004082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G004082P00AtanDown = N3.frac (56014203349) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56014203349 : Int) * (56014203349 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3137590976823122815801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanDown) = N3.frac (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P00AtanDown ^ 2) = (q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanDown) := pow_two q11EdgeS003G004082P00AtanDown
  have hBridge8 : (q11EdgeS003G004082P00AtanDown ^ 2) = N3.frac (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P00AtanDown ^ 2)) = N3.frac (-3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P00AtanH4 = N3.frac (3296307685148822125099775) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a9677ce30dbee826
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3137590976823122815801 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3137590976823122815801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P00AtanDown ^ 2)) * q11EdgeS003G004082P00AtanH5) = N3.frac (-3137590976823122815801) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3137590976823122815801 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3296307685148822125099775 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G004082P00AtanDown ^ 2)) * q11EdgeS003G004082P00AtanH5)) = N3.frac (3296307685148822125099775) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3296307685148822125099775 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3296307685148822125099775 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G004082P00AtanDown ^ 2)) * q11EdgeS003G004082P00AtanH5)) = q11EdgeS003G004082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P00AtanDown ^ 2) 4 1 q11EdgeS003G004082P00AtanH5 q11EdgeS003G004082P00AtanH4 q11EdgeS003G004082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2bff97a1d5bb14ae : q11EdgeS003G004082P00AtanH3 = N3.frac (8970644124236672189323281300133134075788581796239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G004082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P00AtanH3_exact : hsum (-q11EdgeS003G004082P00AtanDown ^ 2) 3 3 = q11EdgeS003G004082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G004082P00AtanDown = N3.frac (56014203349) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56014203349 : Int) * (56014203349 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3137590976823122815801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanDown) = N3.frac (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P00AtanDown ^ 2) = (q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanDown) := pow_two q11EdgeS003G004082P00AtanDown
  have hBridge8 : (q11EdgeS003G004082P00AtanDown ^ 2) = N3.frac (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P00AtanDown ^ 2)) = N3.frac (-3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P00AtanH3 = N3.frac (8970644124236672189323281300133134075788581796239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2bff97a1d5bb14ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P00AtanH4 = N3.frac (3296307685148822125099775) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a9677ce30dbee826
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3137590976823122815801 : Int) * (3296307685148822125099775 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-10342465249755659580288371756981015476071544775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P00AtanDown ^ 2)) * q11EdgeS003G004082P00AtanH4) = N3.frac (-10342465249755659580288371756981015476071544775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-10342465249755659580288371756981015476071544775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8970644124236672189323281300133134075788581796239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G004082P00AtanDown ^ 2)) * q11EdgeS003G004082P00AtanH4)) = N3.frac (8970644124236672189323281300133134075788581796239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8970644124236672189323281300133134075788581796239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8970644124236672189323281300133134075788581796239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G004082P00AtanDown ^ 2)) * q11EdgeS003G004082P00AtanH4)) = q11EdgeS003G004082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P00AtanDown ^ 2) 3 2 q11EdgeS003G004082P00AtanH4 q11EdgeS003G004082P00AtanH3 q11EdgeS003G004082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5d3da7874b695061 : q11EdgeS003G004082P00AtanH2 = N3.frac (18990909813000961081766236869050770375458260331634513939275773867813786317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G004082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P00AtanH2_exact : hsum (-q11EdgeS003G004082P00AtanDown ^ 2) 2 4 = q11EdgeS003G004082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G004082P00AtanDown = N3.frac (56014203349) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56014203349 : Int) * (56014203349 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3137590976823122815801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanDown) = N3.frac (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P00AtanDown ^ 2) = (q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanDown) := pow_two q11EdgeS003G004082P00AtanDown
  have hBridge8 : (q11EdgeS003G004082P00AtanDown ^ 2) = N3.frac (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P00AtanDown ^ 2)) = N3.frac (-3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P00AtanH2 = N3.frac (18990909813000961081766236869050770375458260331634513939275773867813786317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5d3da7874b695061
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P00AtanH3 = N3.frac (8970644124236672189323281300133134075788581796239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2bff97a1d5bb14ae
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3137590976823122815801 : Int) * (8970644124236672189323281300133134075788581796239 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-28146212060496347400581276236228835747242747844359518326948656111572439 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P00AtanDown ^ 2)) * q11EdgeS003G004082P00AtanH3) = N3.frac (-28146212060496347400581276236228835747242747844359518326948656111572439) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-28146212060496347400581276236228835747242747844359518326948656111572439 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18990909813000961081766236869050770375458260331634513939275773867813786317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G004082P00AtanDown ^ 2)) * q11EdgeS003G004082P00AtanH3)) = N3.frac (18990909813000961081766236869050770375458260331634513939275773867813786317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18990909813000961081766236869050770375458260331634513939275773867813786317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18990909813000961081766236869050770375458260331634513939275773867813786317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G004082P00AtanDown ^ 2)) * q11EdgeS003G004082P00AtanH3)) = q11EdgeS003G004082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P00AtanDown ^ 2) 2 3 q11EdgeS003G004082P00AtanH3 q11EdgeS003G004082P00AtanH2 q11EdgeS003G004082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_084c3f48c4e3439f : q11EdgeS003G004082P00AtanH1 = N3.frac (9577387052450360021676287201996804123849180212523633793913566347788093590915024664599734612975963) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G004082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P00AtanH1_exact : hsum (-q11EdgeS003G004082P00AtanDown ^ 2) 1 5 = q11EdgeS003G004082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G004082P00AtanDown = N3.frac (56014203349) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56014203349 : Int) * (56014203349 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3137590976823122815801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanDown) = N3.frac (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P00AtanDown ^ 2) = (q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanDown) := pow_two q11EdgeS003G004082P00AtanDown
  have hBridge8 : (q11EdgeS003G004082P00AtanDown ^ 2) = N3.frac (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P00AtanDown ^ 2)) = N3.frac (-3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P00AtanH1 = N3.frac (9577387052450360021676287201996804123849180212523633793913566347788093590915024664599734612975963) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_084c3f48c4e3439f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P00AtanH2 = N3.frac (18990909813000961081766236869050770375458260331634513939275773867813786317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5d3da7874b695061
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3137590976823122815801 : Int) * (18990909813000961081766236869050770375458260331634513939275773867813786317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-59585707270933514129377136385354830705990581702670695495937781253561812509349691949176365194917 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P00AtanDown ^ 2)) * q11EdgeS003G004082P00AtanH2) = N3.frac (-59585707270933514129377136385354830705990581702670695495937781253561812509349691949176365194917) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-59585707270933514129377136385354830705990581702670695495937781253561812509349691949176365194917 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9577387052450360021676287201996804123849180212523633793913566347788093590915024664599734612975963 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G004082P00AtanDown ^ 2)) * q11EdgeS003G004082P00AtanH2)) = N3.frac (9577387052450360021676287201996804123849180212523633793913566347788093590915024664599734612975963) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9577387052450360021676287201996804123849180212523633793913566347788093590915024664599734612975963 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9577387052450360021676287201996804123849180212523633793913566347788093590915024664599734612975963 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G004082P00AtanDown ^ 2)) * q11EdgeS003G004082P00AtanH2)) = q11EdgeS003G004082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P00AtanDown ^ 2) 1 4 q11EdgeS003G004082P00AtanH2 q11EdgeS003G004082P00AtanH1 q11EdgeS003G004082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_753dab1257e53de5 : q11EdgeS003G004082P00AtanH0 = N3.frac (8707738970915128856024408269471859950696835417318379751550523750776027364768317636952146434215567959332337837513549924797) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G004082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P00AtanH0_exact : hsum (-q11EdgeS003G004082P00AtanDown ^ 2) 0 6 = q11EdgeS003G004082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G004082P00AtanDown = N3.frac (56014203349) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56014203349 : Int) * (56014203349 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3137590976823122815801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanDown) = N3.frac (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P00AtanDown ^ 2) = (q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanDown) := pow_two q11EdgeS003G004082P00AtanDown
  have hBridge8 : (q11EdgeS003G004082P00AtanDown ^ 2) = N3.frac (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P00AtanDown ^ 2)) = N3.frac (-3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P00AtanH0 = N3.frac (8707738970915128856024408269471859950696835417318379751550523750776027364768317636952146434215567959332337837513549924797) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_753dab1257e53de5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P00AtanH1 = N3.frac (9577387052450360021676287201996804123849180212523633793913566347788093590915024664599734612975963) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_084c3f48c4e3439f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3137590976823122815801 : Int) * (9577387052450360021676287201996804123849180212523633793913566347788093590915024664599734612975963 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-30049923197310854090591663135987846717647563300037701533689794549503895278903788235081250467710933172939985616889591363 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P00AtanDown ^ 2)) * q11EdgeS003G004082P00AtanH1) = N3.frac (-30049923197310854090591663135987846717647563300037701533689794549503895278903788235081250467710933172939985616889591363) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-30049923197310854090591663135987846717647563300037701533689794549503895278903788235081250467710933172939985616889591363 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8707738970915128856024408269471859950696835417318379751550523750776027364768317636952146434215567959332337837513549924797 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G004082P00AtanDown ^ 2)) * q11EdgeS003G004082P00AtanH1)) = N3.frac (8707738970915128856024408269471859950696835417318379751550523750776027364768317636952146434215567959332337837513549924797) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8707738970915128856024408269471859950696835417318379751550523750776027364768317636952146434215567959332337837513549924797 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8707738970915128856024408269471859950696835417318379751550523750776027364768317636952146434215567959332337837513549924797 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G004082P00AtanDown ^ 2)) * q11EdgeS003G004082P00AtanH1)) = q11EdgeS003G004082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P00AtanDown ^ 2) 0 5 q11EdgeS003G004082P00AtanH1 q11EdgeS003G004082P00AtanH0 q11EdgeS003G004082P00AtanH1_exact hBridge33
theorem q11EdgeS003G004082P00AtanP0_exact : (q11EdgeS003G004082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G004082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G004082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G004082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5d102eed24d29c71 : q11EdgeS003G004082P00AtanP1 = N3.frac (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G004082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P00AtanP1_exact : (q11EdgeS003G004082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G004082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G004082P00AtanP1 = N3.frac (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5d102eed24d29c71
  have hBridge2 : q11EdgeS003G004082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G004082P00AtanDown = N3.frac (56014203349) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56014203349 : Int) * (56014203349 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3137590976823122815801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanDown) = N3.frac (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P00AtanDown ^ 2) = (q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanDown) := pow_two q11EdgeS003G004082P00AtanDown
  have hBridge10 : (q11EdgeS003G004082P00AtanDown ^ 2) = N3.frac (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3137590976823122815801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3137590976823122815801 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P00AtanP0 * (q11EdgeS003G004082P00AtanDown ^ 2)) = N3.frac (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3137590976823122815801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3137590976823122815801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P00AtanP0 * (q11EdgeS003G004082P00AtanDown ^ 2)) = q11EdgeS003G004082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P00AtanDown ^ 2) 0 q11EdgeS003G004082P00AtanP0 q11EdgeS003G004082P00AtanP1 q11EdgeS003G004082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9facbe0a3f5ff55d : q11EdgeS003G004082P00AtanP2 = N3.frac (9844477137841878014671386793444166975271601) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G004082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P00AtanP2_exact : (q11EdgeS003G004082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G004082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G004082P00AtanP2 = N3.frac (9844477137841878014671386793444166975271601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9facbe0a3f5ff55d
  have hBridge2 : q11EdgeS003G004082P00AtanP1 = N3.frac (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5d102eed24d29c71
  have hBridge3 : q11EdgeS003G004082P00AtanDown = N3.frac (56014203349) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56014203349 : Int) * (56014203349 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3137590976823122815801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanDown) = N3.frac (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P00AtanDown ^ 2) = (q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanDown) := pow_two q11EdgeS003G004082P00AtanDown
  have hBridge10 : (q11EdgeS003G004082P00AtanDown ^ 2) = N3.frac (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3137590976823122815801 : Int) * (3137590976823122815801 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (9844477137841878014671386793444166975271601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P00AtanP1 * (q11EdgeS003G004082P00AtanDown ^ 2)) = N3.frac (9844477137841878014671386793444166975271601) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9844477137841878014671386793444166975271601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (9844477137841878014671386793444166975271601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P00AtanP1 * (q11EdgeS003G004082P00AtanDown ^ 2)) = q11EdgeS003G004082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P00AtanDown ^ 2) 1 q11EdgeS003G004082P00AtanP1 q11EdgeS003G004082P00AtanP2 q11EdgeS003G004082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ab216ba17b05039e : q11EdgeS003G004082P00AtanP3 = N3.frac (30887942639234198315514714652250261748574757534236949351869367401) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G004082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P00AtanP3_exact : (q11EdgeS003G004082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G004082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G004082P00AtanP3 = N3.frac (30887942639234198315514714652250261748574757534236949351869367401) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ab216ba17b05039e
  have hBridge2 : q11EdgeS003G004082P00AtanP2 = N3.frac (9844477137841878014671386793444166975271601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9facbe0a3f5ff55d
  have hBridge3 : q11EdgeS003G004082P00AtanDown = N3.frac (56014203349) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56014203349 : Int) * (56014203349 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3137590976823122815801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanDown) = N3.frac (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P00AtanDown ^ 2) = (q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanDown) := pow_two q11EdgeS003G004082P00AtanDown
  have hBridge10 : (q11EdgeS003G004082P00AtanDown ^ 2) = N3.frac (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9844477137841878014671386793444166975271601 : Int) * (3137590976823122815801 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (30887942639234198315514714652250261748574757534236949351869367401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P00AtanP2 * (q11EdgeS003G004082P00AtanDown ^ 2)) = N3.frac (30887942639234198315514714652250261748574757534236949351869367401) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30887942639234198315514714652250261748574757534236949351869367401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (30887942639234198315514714652250261748574757534236949351869367401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P00AtanP2 * (q11EdgeS003G004082P00AtanDown ^ 2)) = q11EdgeS003G004082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P00AtanDown ^ 2) 2 q11EdgeS003G004082P00AtanP2 q11EdgeS003G004082P00AtanP3 q11EdgeS003G004082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_680bf14b10db1df6 : q11EdgeS003G004082P00AtanP4 = N3.frac (96913730117491414504859594303876722305175408072235999652326333300653109014227717103201) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G004082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P00AtanP4_exact : (q11EdgeS003G004082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G004082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G004082P00AtanP4 = N3.frac (96913730117491414504859594303876722305175408072235999652326333300653109014227717103201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_680bf14b10db1df6
  have hBridge2 : q11EdgeS003G004082P00AtanP3 = N3.frac (30887942639234198315514714652250261748574757534236949351869367401) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ab216ba17b05039e
  have hBridge3 : q11EdgeS003G004082P00AtanDown = N3.frac (56014203349) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56014203349 : Int) * (56014203349 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3137590976823122815801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanDown) = N3.frac (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P00AtanDown ^ 2) = (q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanDown) := pow_two q11EdgeS003G004082P00AtanDown
  have hBridge10 : (q11EdgeS003G004082P00AtanDown ^ 2) = N3.frac (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30887942639234198315514714652250261748574757534236949351869367401 : Int) * (3137590976823122815801 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (96913730117491414504859594303876722305175408072235999652326333300653109014227717103201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P00AtanP3 * (q11EdgeS003G004082P00AtanDown ^ 2)) = N3.frac (96913730117491414504859594303876722305175408072235999652326333300653109014227717103201) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96913730117491414504859594303876722305175408072235999652326333300653109014227717103201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (96913730117491414504859594303876722305175408072235999652326333300653109014227717103201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P00AtanP3 * (q11EdgeS003G004082P00AtanDown ^ 2)) = q11EdgeS003G004082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P00AtanDown ^ 2) 3 q11EdgeS003G004082P00AtanP3 q11EdgeS003G004082P00AtanP4 q11EdgeS003G004082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dceaaf3021b557f3 : q11EdgeS003G004082P00AtanP5 = N3.frac (304075645146912384332010682904547089182733786578779754179116362015320398235960362196200452187582854030479001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G004082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P00AtanP5_exact : (q11EdgeS003G004082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G004082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G004082P00AtanP5 = N3.frac (304075645146912384332010682904547089182733786578779754179116362015320398235960362196200452187582854030479001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dceaaf3021b557f3
  have hBridge2 : q11EdgeS003G004082P00AtanP4 = N3.frac (96913730117491414504859594303876722305175408072235999652326333300653109014227717103201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_680bf14b10db1df6
  have hBridge3 : q11EdgeS003G004082P00AtanDown = N3.frac (56014203349) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56014203349 : Int) * (56014203349 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3137590976823122815801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanDown) = N3.frac (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P00AtanDown ^ 2) = (q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanDown) := pow_two q11EdgeS003G004082P00AtanDown
  have hBridge10 : (q11EdgeS003G004082P00AtanDown ^ 2) = N3.frac (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (96913730117491414504859594303876722305175408072235999652326333300653109014227717103201 : Int) * (3137590976823122815801 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (304075645146912384332010682904547089182733786578779754179116362015320398235960362196200452187582854030479001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P00AtanP4 * (q11EdgeS003G004082P00AtanDown ^ 2)) = N3.frac (304075645146912384332010682904547089182733786578779754179116362015320398235960362196200452187582854030479001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (304075645146912384332010682904547089182733786578779754179116362015320398235960362196200452187582854030479001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (304075645146912384332010682904547089182733786578779754179116362015320398235960362196200452187582854030479001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P00AtanP4 * (q11EdgeS003G004082P00AtanDown ^ 2)) = q11EdgeS003G004082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P00AtanDown ^ 2) 4 q11EdgeS003G004082P00AtanP4 q11EdgeS003G004082P00AtanP5 q11EdgeS003G004082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5237ffe7811b2770 : q11EdgeS003G004082P00AtanP6 = N3.frac (954065000484622092592592708729307764159216477134579372043597958687743312465957356417666446817239770686428811552650813179921494801) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G004082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P00AtanP6_exact : (q11EdgeS003G004082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G004082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G004082P00AtanP6 = N3.frac (954065000484622092592592708729307764159216477134579372043597958687743312465957356417666446817239770686428811552650813179921494801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5237ffe7811b2770
  have hBridge2 : q11EdgeS003G004082P00AtanP5 = N3.frac (304075645146912384332010682904547089182733786578779754179116362015320398235960362196200452187582854030479001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dceaaf3021b557f3
  have hBridge3 : q11EdgeS003G004082P00AtanDown = N3.frac (56014203349) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56014203349 : Int) * (56014203349 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3137590976823122815801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanDown) = N3.frac (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P00AtanDown ^ 2) = (q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanDown) := pow_two q11EdgeS003G004082P00AtanDown
  have hBridge10 : (q11EdgeS003G004082P00AtanDown ^ 2) = N3.frac (3137590976823122815801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (304075645146912384332010682904547089182733786578779754179116362015320398235960362196200452187582854030479001 : Int) * (3137590976823122815801 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (954065000484622092592592708729307764159216477134579372043597958687743312465957356417666446817239770686428811552650813179921494801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P00AtanP5 * (q11EdgeS003G004082P00AtanDown ^ 2)) = N3.frac (954065000484622092592592708729307764159216477134579372043597958687743312465957356417666446817239770686428811552650813179921494801) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (954065000484622092592592708729307764159216477134579372043597958687743312465957356417666446817239770686428811552650813179921494801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (954065000484622092592592708729307764159216477134579372043597958687743312465957356417666446817239770686428811552650813179921494801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P00AtanP5 * (q11EdgeS003G004082P00AtanDown ^ 2)) = q11EdgeS003G004082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P00AtanDown ^ 2) 5 q11EdgeS003G004082P00AtanP5 q11EdgeS003G004082P00AtanP6 q11EdgeS003G004082P00AtanP5_exact hBridge19
def q11EdgeS003G004082P00AtanSeries : QI := ⟨((147415526314555783933532704378208497431645427096622350244721626892909248513873076997005974902559754821495224697570850488414043912859110344895486525093620287 : Rat) / (3465 * 2 ^ 507)), ((147415526315904689524221706917109373739779223955829381740248873984744166620904512741715094487718465426053624999270714340426231832835679120253548090374837697 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS003G004082P00AtanShifted : QI := ⟨((147415526314555783933532704378208497431645427096622350244721626892909248513873076997005974902559754821495224697570850488414043912859110344895486525093620287 : Rat) / (3465 * 2 ^ 507)), ((147415526315904689524221706917109373739779223955829381740248873984744166620904512741715094487718465426053624999270714340426231832835679120253548090374837697 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS003G004082P00AtanPositive : QI := ⟨((40685441780563758126112890469104015887704327055721406249226975098154032474348595618756689489387388609907075753265868956374465329040517445428990148335609785876143084683267 : Rat) / (66089630126953125 * 2 ^ 507)), ((40685441780589486458593284328032150052878335355184524141978342142472041251665444043336292796960053193064949671006534180657874337652155438074789818619830917346538389225469 : Rat) / (66089630126953125 * 2 ^ 507))⟩
def q11EdgeS003G004082P00AtanValue : QI := ⟨((403866423431 : Rat) / 274877906944), ((807732846863 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_44c1cc0c918ce1ca : q11EdgeS003G004082P00AtanSeries.lo = N3.frac (147415526314555783933532704378208497431645427096622350244721626892909248513873076997005974902559754821495224697570850488414043912859110344895486525093620287) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G004082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d36e4ca528f3cb29 : q11EdgeS003G004082P00AtanSeries.hi = N3.frac (147415526315904689524221706917109373739779223955829381740248873984744166620904512741715094487718465426053624999270714340426231832835679120253548090374837697) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G004082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P00AtanSeries_exact : atser q11EdgeS003G004082P00AtanRatio = q11EdgeS003G004082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G004082P00AtanRatio q11EdgeS003G004082P00AtanDown q11EdgeS003G004082P00AtanUp q11EdgeS003G004082P00AtanH0 q11EdgeS003G004082P00AtanP6 q11EdgeS003G004082P00AtanSeries
    q11EdgeS003G004082P00AtanDown_exact q11EdgeS003G004082P00AtanUp_exact q11EdgeS003G004082P00AtanH0_exact q11EdgeS003G004082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P00AtanDown = N3.frac (56014203349) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G004082P00AtanUp = N3.frac (112028406699) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G004082P00AtanH0 = N3.frac (8707738970915128856024408269471859950696835417318379751550523750776027364768317636952146434215567959332337837513549924797) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_753dab1257e53de5
  have hBridge7 : q11EdgeS003G004082P00AtanP6 = N3.frac (954065000484622092592592708729307764159216477134579372043597958687743312465957356417666446817239770686428811552650813179921494801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5237ffe7811b2770
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (56014203349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56014203349 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G004082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (56014203349 : Int) * (8707738970915128856024408269471859950696835417318379751550523750776027364768317636952146434215567959332337837513549924797 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (487757061426852024361888948513593952111581653316456999678555135423422593364521142388860686948176074975570533902050906030442815545153 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanH0) = N3.frac (487757061426852024361888948513593952111581653316456999678555135423422593364521142388860686948176074975570533902050906030442815545153) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (56014203349 : Int) * (954065000484622092592592708729307764159216477134579372043597958687743312465957356417666446817239770686428811552650813179921494801 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (53441190945309405441899394597898172497618885762727737785230821751536555098382982002341638528075162354119752764922583069450331933639260288549 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanP6) = N3.frac (53441190945309405441899394597898172497618885762727737785230821751536555098382982002341638528075162354119752764922583069450331933639260288549) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (53441190945309405441899394597898172497618885762727737785230821751536555098382982002341638528075162354119752764922583069450331933639260288549 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (4110860841946877341684568815222936345970683520209825983479293980887427315260229384795510656005781719547673289609429466880794764126096945273 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanP6) / (13 : Rat)) = N3.frac (4110860841946877341684568815222936345970683520209825983479293980887427315260229384795510656005781719547673289609429466880794764126096945273) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((487757061426852024361888948513593952111581653316456999678555135423422593364521142388860686948176074975570533902050906030442815545153 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (4110860841946877341684568815222936345970683520209825983479293980887427315260229384795510656005781719547673289609429466880794764126096945273 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (147415526314555783933532704378208497431645427096622350244721626892909248513873076997005974902559754821495224697570850488414043912859110344895486525093620287 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanH0) - ((q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanP6) / (13 : Rat))) = N3.frac (147415526314555783933532704378208497431645427096622350244721626892909248513873076997005974902559754821495224697570850488414043912859110344895486525093620287) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((487757061426852024361888948513593952111581653316456999678555135423422593364521142388860686948176074975570533902050906030442815545153 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (4110860841946877341684568815222936345970683520209825983479293980887427315260229384795510656005781719547673289609429466880794764126096945273 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (147415526314584272199167396238186371493534922045499927081516680986974760021160626868300728292196387710341344764887315864311037259064594252610880376924362177 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanH0) + ((q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanP6) / (13 : Rat))) = N3.frac (147415526314584272199167396238186371493534922045499927081516680986974760021160626868300728292196387710341344764887315864311037259064594252610880376924362177) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((112028406699 : Int) * 549755813888 - (56014203349 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G004082P00AtanUp - q11EdgeS003G004082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((147415526314584272199167396238186371493534922045499927081516680986974760021160626868300728292196387710341344764887315864311037259064594252610880376924362177 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 507 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (147415526315904689524221706917109373739779223955829381740248873984744166620904512741715094487718465426053624999270714340426231832835679120253548090374837697 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanH0) + ((q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G004082P00AtanUp - q11EdgeS003G004082P00AtanDown)) = N3.frac (147415526315904689524221706917109373739779223955829381740248873984744166620904512741715094487718465426053624999270714340426231832835679120253548090374837697) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G004082P00AtanSeries.lo = N3.frac (147415526314555783933532704378208497431645427096622350244721626892909248513873076997005974902559754821495224697570850488414043912859110344895486525093620287) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_44c1cc0c918ce1ca
  have hBridge52 : q11EdgeS003G004082P00AtanSeries.hi = N3.frac (147415526315904689524221706917109373739779223955829381740248873984744166620904512741715094487718465426053624999270714340426231832835679120253548090374837697) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d36e4ca528f3cb29
  have hInt53 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (147415526314555783933532704378208497431645427096622350244721626892909248513873076997005974902559754821495224697570850488414043912859110344895486525093620287 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (147415526314555783933532704378208497431645427096622350244721626892909248513873076997005974902559754821495224697570850488414043912859110344895486525093620287 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanH0) - ((q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanP6) / (13 : Rat))) = q11EdgeS003G004082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (147415526315904689524221706917109373739779223955829381740248873984744166620904512741715094487718465426053624999270714340426231832835679120253548090374837697 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (147415526315904689524221706917109373739779223955829381740248873984744166620904512741715094487718465426053624999270714340426231832835679120253548090374837697 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanH0) + ((q11EdgeS003G004082P00AtanDown * q11EdgeS003G004082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G004082P00AtanUp - q11EdgeS003G004082P00AtanDown)) = q11EdgeS003G004082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4492b975232c55cf : q11EdgeS003G004082P00AtanShifted.lo = N3.frac (147415526314555783933532704378208497431645427096622350244721626892909248513873076997005974902559754821495224697570850488414043912859110344895486525093620287) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G004082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f85463058e3c236c : q11EdgeS003G004082P00AtanShifted.hi = N3.frac (147415526315904689524221706917109373739779223955829381740248873984744166620904512741715094487718465426053624999270714340426231832835679120253548090374837697) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G004082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P00AtanShifted_exact : atanS q11EdgeS003G004082P00AtanReduced = q11EdgeS003G004082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G004082P00AtanReduced q11EdgeS003G004082P00AtanRatio q11EdgeS003G004082P00AtanIndex q11EdgeS003G004082P00AtanSeries q11EdgeS003G004082P00AtanShifted
    q11EdgeS003G004082P00AtanIndex_exact q11EdgeS003G004082P00AtanRatio_exact q11EdgeS003G004082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P00AtanSeries.lo = N3.frac (147415526314555783933532704378208497431645427096622350244721626892909248513873076997005974902559754821495224697570850488414043912859110344895486525093620287) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_44c1cc0c918ce1ca
  have hBridge5 : q11EdgeS003G004082P00AtanSeries.hi = N3.frac (147415526315904689524221706917109373739779223955829381740248873984744166620904512741715094487718465426053624999270714340426231832835679120253548090374837697) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d36e4ca528f3cb29
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (147415526314555783933532704378208497431645427096622350244721626892909248513873076997005974902559754821495224697570850488414043912859110344895486525093620287 : Int) * 1) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (147415526314555783933532704378208497431645427096622350244721626892909248513873076997005974902559754821495224697570850488414043912859110344895486525093620287 : Int) * 1 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G004082P00AtanSeries.lo) = N3.frac (147415526314555783933532704378208497431645427096622350244721626892909248513873076997005974902559754821495224697570850488414043912859110344895486525093620287) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (147415526315904689524221706917109373739779223955829381740248873984744166620904512741715094487718465426053624999270714340426231832835679120253548090374837697 : Int) * 1) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (147415526315904689524221706917109373739779223955829381740248873984744166620904512741715094487718465426053624999270714340426231832835679120253548090374837697 : Int) * 1 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G004082P00AtanSeries.hi) = N3.frac (147415526315904689524221706917109373739779223955829381740248873984744166620904512741715094487718465426053624999270714340426231832835679120253548090374837697) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G004082P00AtanShifted.lo = N3.frac (147415526314555783933532704378208497431645427096622350244721626892909248513873076997005974902559754821495224697570850488414043912859110344895486525093620287) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4492b975232c55cf
  have hBridge17 : q11EdgeS003G004082P00AtanShifted.hi = N3.frac (147415526315904689524221706917109373739779223955829381740248873984744166620904512741715094487718465426053624999270714340426231832835679120253548090374837697) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f85463058e3c236c
  have hInt18 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (147415526314555783933532704378208497431645427096622350244721626892909248513873076997005974902559754821495224697570850488414043912859110344895486525093620287 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (147415526314555783933532704378208497431645427096622350244721626892909248513873076997005974902559754821495224697570850488414043912859110344895486525093620287 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G004082P00AtanSeries.lo) = q11EdgeS003G004082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (147415526315904689524221706917109373739779223955829381740248873984744166620904512741715094487718465426053624999270714340426231832835679120253548090374837697 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (147415526315904689524221706917109373739779223955829381740248873984744166620904512741715094487718465426053624999270714340426231832835679120253548090374837697 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G004082P00AtanSeries.hi) = q11EdgeS003G004082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G004082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7d41d5fe68ac4760 : q11EdgeS003G004082P00AtanPositive.lo = N3.frac (40685441780563758126112890469104015887704327055721406249226975098154032474348595618756689489387388609907075753265868956374465329040517445428990148335609785876143084683267) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G004082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e59c402cdb080d6d : q11EdgeS003G004082P00AtanPositive.hi = N3.frac (40685441780589486458593284328032150052878335355184524141978342142472041251665444043336292796960053193064949671006534180657874337652155438074789818619830917346538389225469) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G004082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P00AtanPositive_exact : atanP q11EdgeS003G004082P00AtanMagnitude = q11EdgeS003G004082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G004082P00AtanMagnitude q11EdgeS003G004082P00AtanReduced q11EdgeS003G004082P00AtanShifted q11EdgeS003G004082P00AtanPositive
    q11EdgeS003G004082P00AtanReduced_exact q11EdgeS003G004082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P00AtanMagnitude = N3.frac (896970216149006132397) (91391615725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (91391615725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91391615724999999999 rfl
  have hInt7 : (1 : Int) * 91391615725000000000 < (896970216149006132397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 805578600424006132396 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G004082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G004082P00AtanShifted.lo = N3.frac (147415526314555783933532704378208497431645427096622350244721626892909248513873076997005974902559754821495224697570850488414043912859110344895486525093620287) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4492b975232c55cf
  have hBridge24 : q11EdgeS003G004082P00AtanShifted.hi = N3.frac (147415526315904689524221706917109373739779223955829381740248873984744166620904512741715094487718465426053624999270714340426231832835679120253548090374837697) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f85463058e3c236c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) - (147415526315904689524221706917109373739779223955829381740248873984744166620904512741715094487718465426053624999270714340426231832835679120253548090374837697 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (40685441780563758126112890469104015887704327055721406249226975098154032474348595618756689489387388609907075753265868956374465329040517445428990148335609785876143084683267 : Int) * 100000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G004082P00AtanShifted.hi) = N3.frac (40685441780563758126112890469104015887704327055721406249226975098154032474348595618756689489387388609907075753265868956374465329040517445428990148335609785876143084683267) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) - (147415526314555783933532704378208497431645427096622350244721626892909248513873076997005974902559754821495224697570850488414043912859110344895486525093620287 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (40685441780589486458593284328032150052878335355184524141978342142472041251665444043336292796960053193064949671006534180657874337652155438074789818619830917346538389225469 : Int) * 200000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G004082P00AtanShifted.lo) = N3.frac (40685441780589486458593284328032150052878335355184524141978342142472041251665444043336292796960053193064949671006534180657874337652155438074789818619830917346538389225469) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G004082P00AtanPositive.lo = N3.frac (40685441780563758126112890469104015887704327055721406249226975098154032474348595618756689489387388609907075753265868956374465329040517445428990148335609785876143084683267) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7d41d5fe68ac4760
  have hBridge46 : q11EdgeS003G004082P00AtanPositive.hi = N3.frac (40685441780589486458593284328032150052878335355184524141978342142472041251665444043336292796960053193064949671006534180657874337652155438074789818619830917346538389225469) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e59c402cdb080d6d
  have hInt47 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (40685441780563758126112890469104015887704327055721406249226975098154032474348595618756689489387388609907075753265868956374465329040517445428990148335609785876143084683267 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (40685441780563758126112890469104015887704327055721406249226975098154032474348595618756689489387388609907075753265868956374465329040517445428990148335609785876143084683267 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G004082P00AtanShifted.hi) = q11EdgeS003G004082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (40685441780589486458593284328032150052878335355184524141978342142472041251665444043336292796960053193064949671006534180657874337652155438074789818619830917346538389225469 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (40685441780589486458593284328032150052878335355184524141978342142472041251665444043336292796960053193064949671006534180657874337652155438074789818619830917346538389225469 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G004082P00AtanShifted.lo) = q11EdgeS003G004082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G004082P00AtanValue_exact : atanI q11EdgeS003G004082P00AtanArgument = q11EdgeS003G004082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G004082P00AtanArgument q11EdgeS003G004082P00AtanMagnitude q11EdgeS003G004082P00AtanPositive q11EdgeS003G004082P00AtanValue
    q11EdgeS003G004082P00AtanMagnitude_exact q11EdgeS003G004082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P00AtanArgument = N3.frac (896970216149006132397) (91391615725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (91391615725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91391615724999999999 rfl
  have hInt7 : (0 : Int) * 91391615725000000000 ≤ (896970216149006132397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 896970216149006132397 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G004082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G004082P00AtanPositive.lo = N3.frac (40685441780563758126112890469104015887704327055721406249226975098154032474348595618756689489387388609907075753265868956374465329040517445428990148335609785876143084683267) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7d41d5fe68ac4760
  have hBridge10 : q11EdgeS003G004082P00AtanPositive.hi = N3.frac (40685441780589486458593284328032150052878335355184524141978342142472041251665444043336292796960053193064949671006534180657874337652155438074789818619830917346538389225469) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e59c402cdb080d6d
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1615465693724 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) ≤ (40685441780563758126112890469104015887704327055721406249226975098154032474348595618756689489387388609907075753265868956374465329040517445428990148335609785876143084683267 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16163906820574028322814957103123491551458172308010875738234176265097899825122719148822523061751390334738102969842162514181494755676013033231626781183297364784712559624192 rfl
  have hInt13 : (40685441780563758126112890469104015887704327055721406249226975098154032474348595618756689489387388609907075753265868956374465329040517445428990148335609785876143084683267 : Int) * 1099511627776 < ((1615465693724 : Int)+1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11527251520148949166432362964033810847054192656684484358346889629562997646904129807892640194863008846238025839977162793550286967789545772749289596007102635215287440375807 rfl
  have hBridge14 : (rdn q11EdgeS003G004082P00AtanPositive.lo) = N3.frac (1615465693724) 1099511627776 := root129_rdn_cert (1615465693724 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1615465693726 : Int)-1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) < (40685441780589486458593284328032150052878335355184524141978342142472041251665444043336292796960053193064949671006534180657874337652155438074789818619830917346538389225469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16761349205331034269234543588958904782172228478562085788988872909140519372876671389681383034715456840175119140949999415414204143838766710658783235343739016168480067026943 rfl
  have hInt17 : (40685441780589486458593284328032150052878335355184524141978342142472041251665444043336292796960053193064949671006534180657874337652155438074789818619830917346538389225469 : Int) * 1099511627776 ≤ (1615465693726 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10929809135391943220012776478198397616340136486133274307592192985520378099150177567033780221898942340801009668869325892317577579626792095322133141846660983831519932973056 rfl
  have hBridge18 : (rup q11EdgeS003G004082P00AtanPositive.hi) = N3.frac (1615465693726) 1099511627776 := root129_rup_cert (1615465693726 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G004082P00AtanValue.lo = N3.frac (403866423431) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G004082P00AtanValue.hi = N3.frac (807732846863) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1615465693724 : Int) * 274877906944 = (403866423431 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G004082P00AtanPositive.lo) = q11EdgeS003G004082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1615465693726 : Int) * 549755813888 = (807732846863 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G004082P00AtanPositive.hi) = q11EdgeS003G004082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G004082P00 : EV := ⟨⟨((-205297349749 : Rat) / 1099511627776), ((-102648674873 : Rat) / 549755813888)⟩, ⟨((1677344080197 : Rat) / 2199023255552), ((1677344080199 : Rat) / 2199023255552)⟩, ⟨((403866423431 : Rat) / 274877906944), ((807732846863 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G004082P00AtU_exact : edge q11EdgeS003G004082P00U q11EdgeS003G004082Y = q11EdgeS003G004082P00 := by
  refine q11Edge082_exact q11EdgeS003G004082P00U q11EdgeS003G004082Y q11EdgeS003G004082P00LogArgument q11EdgeS003G004082P00AtanArgument q11EdgeS003G004082P00LogValue q11EdgeS003G004082P00AtanValue q11EdgeS003G004082P00
    q11EdgeS003G004082P00LogArgument_exact q11EdgeS003G004082P00AtanArgument_exact q11EdgeS003G004082P00LogValue_exact q11EdgeS003G004082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P00U = N3.frac (2690910648447018397191) (1261467645059924045000) := rfl
  have hBridge5 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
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
  have hInt17 : 0 < (1261467645059924045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1261467645059924044999 rfl
  have hInt18 : (0 : Int) * 1261467645059924045000 ≤ (2690910648447018397191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2690910648447018397191 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G004082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252293529011984809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252293529011984808 rfl
  have hInt22 : (0 : Int) * 252293529011984809 ≤ (54834969435000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54834969435000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G004082P00LogValue.lo = N3.frac (1677344080197) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G004082P00LogValue.hi = N3.frac (1677344080199) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1677344080197 : Int) * (2199023255552 : Int) = (1677344080197 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P00LogValue.lo) = N3.frac (1677344080197) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1677344080199 : Int) * (2199023255552 : Int) = (1677344080199 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P00LogValue.hi) = N3.frac (1677344080199) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G004082P00AtanValue.lo = N3.frac (403866423431) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G004082P00AtanValue.hi = N3.frac (807732846863) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1677344080197 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-521679175355 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P00LogValue.lo) - (1 : Rat)) = N3.frac (-521679175355) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (554799337522637796712348909568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2690910648447018397191 : Int) * (-521679175355 : Int) * (554799337522637796712348909568000 : Int) = (-280758409607165773771022945685561 : Int) * 1261467645059924045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P00LogValue.lo) - (1 : Rat))) = N3.frac (-280758409607165773771022945685561) (554799337522637796712348909568000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1083592456098901946703806464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (54834969435000000 : Int) * (403866423431 : Int) * (1083592456098901946703806464 : Int) = (346031296635338325491953125 : Int) * 252293529011984809 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G004082Y * q11EdgeS003G004082P00AtanValue.lo) = N3.frac (346031296635338325491953125) (1083592456098901946703806464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (554799337522637796712348909568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1083592456098901946703806464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (554799337522637796712348909568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-280758409607165773771022945685561 : Int) * 1083592456098901946703806464 + (346031296635338325491953125 : Int) * 554799337522637796712348909568000) * (554799337522637796712348909568000 : Int) = (-103590385729872551119142945685561 : Int) * 554799337522637796712348909568000 * 1083592456098901946703806464 := rfl
  have hBridge57 : ((q11EdgeS003G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P00AtanValue.lo)) = N3.frac (-103590385729872551119142945685561) (554799337522637796712348909568000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1677344080199 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-521679175353 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P00LogValue.hi) - (1 : Rat)) = N3.frac (-521679175353) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2773996687613188983561744547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2690910648447018397191 : Int) * (-521679175353 : Int) * (2773996687613188983561744547840000 : Int) = (-1403792048030447047558220691633423 : Int) * 1261467645059924045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1403792048030447047558220691633423) (2773996687613188983561744547840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2167184912197803893407612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (54834969435000000 : Int) * (807732846863 : Int) * (2167184912197803893407612928 : Int) = (692062593271533447381328125 : Int) * 252293529011984809 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G004082Y * q11EdgeS003G004082P00AtanValue.hi) = N3.frac (692062593271533447381328125) (2167184912197803893407612928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2773996687613188983561744547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2167184912197803893407612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2773996687613188983561744547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1403792048030447047558220691633423 : Int) * 2167184912197803893407612928 + (692062593271533447381328125 : Int) * 2773996687613188983561744547840000) * (2773996687613188983561744547840000 : Int) = (-517951928642884234910120691633423 : Int) * 2773996687613188983561744547840000 * 2167184912197803893407612928 := rfl
  have hBridge77 : ((q11EdgeS003G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P00AtanValue.hi)) = N3.frac (-517951928642884234910120691633423) (2773996687613188983561744547840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (554799337522637796712348909568000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-205297349749 : Int) * 554799337522637796712348909568000 ≤ (-103590385729872551119142945685561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102580446671225710141737128689664 rfl
  have hInt80 : (-103590385729872551119142945685561 : Int) * 1099511627776 < ((-205297349749 : Int)+1) * 554799337522637796712348909568000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452218890851412086570611780878335 rfl
  have hBridge81 : (rdn ((q11EdgeS003G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P00AtanValue.lo))) = N3.frac (-205297349749) 1099511627776 := root129_rdn_cert (-205297349749 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2773996687613188983561744547840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-205297349746 : Int)-1) * 2773996687613188983561744547840000 < (-517951928642884234910120691633423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2088117682727737492894986379722751 rfl
  have hInt84 : (-517951928642884234910120691633423 : Int) * 1099511627776 ≤ (-205297349746 : Int) * 2773996687613188983561744547840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 685879004885451490666758168117248 rfl
  have hBridge85 : (rup ((q11EdgeS003G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P00AtanValue.hi))) = N3.frac (-205297349746) 1099511627776 := root129_rup_cert (-205297349746 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G004082P00.g.lo = N3.frac (-205297349749) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-205297349749 : Int) * 1099511627776 = (-205297349749 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P00AtanValue.lo))) = q11EdgeS003G004082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G004082P00.g.hi = N3.frac (-102648674873) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-205297349746 : Int) * 549755813888 = (-102648674873 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P00AtanValue.hi))) = q11EdgeS003G004082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G004082P00.l.lo = N3.frac (1677344080197) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1677344080197 : Int) * 2199023255552 = (1677344080197 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P00LogValue.lo) = q11EdgeS003G004082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G004082P00.l.hi = N3.frac (1677344080199) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1677344080199 : Int) * 2199023255552 = (1677344080199 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P00LogValue.hi) = q11EdgeS003G004082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G004082P00.a.lo = N3.frac (403866423431) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (403866423431 : Int) * 274877906944 = (403866423431 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G004082P00AtanValue.lo = q11EdgeS003G004082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G004082P00.a.hi = N3.frac (807732846863) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (807732846863 : Int) * 549755813888 = (807732846863 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G004082P00AtanValue.hi = q11EdgeS003G004082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G004082P00_exact : edge (q11EdgeS003G004082X - pinnedEdge 0) q11EdgeS003G004082Y = q11EdgeS003G004082P00 := by
  rw [q11EdgeS003G004082P00U_exact]
  exact q11EdgeS003G004082P00AtU_exact

end Li2Lean.P0.Q11Data
end
