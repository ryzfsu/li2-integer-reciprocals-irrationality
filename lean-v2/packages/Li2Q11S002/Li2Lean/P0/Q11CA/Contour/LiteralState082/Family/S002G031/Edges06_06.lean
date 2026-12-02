/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G031.Coordinates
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
def q11EdgeS002G031082P06U : Rat := ((11183573945004186369 : Rat) / 8058795039989405000)
def q11EdgeS002G031082P06LogArgument : Rat := ((127538942737044010243545128935685404161 : Rat) / 64944177496557835733102512254025000000)
def q11EdgeS002G031082P06AtanArgument : Rat := ((3727857981668062123 : Rat) / 523515526000000000)
theorem q11EdgeS002G031082P06U_exact : q11EdgeS002G031082X - pinnedEdge 6 = q11EdgeS002G031082P06U := by
  have hBridge1 : q11EdgeS002G031082X = N3.frac (19242368984993591369) (8058795039989405000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19242368984993591369 : Int) * 32 - (32 : Int) * 8058795039989405000) * (8058795039989405000 : Int) = (11183573945004186369 : Int) * 8058795039989405000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G031082X - pinnedEdge 6) = N3.frac (11183573945004186369) (8058795039989405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G031082P06U = N3.frac (11183573945004186369) (8058795039989405000) := rfl
  have hInt9 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11183573945004186369 : Int) * 8058795039989405000 = (11183573945004186369 : Int) * 8058795039989405000 := rfl
  have hBridge12 : (q11EdgeS002G031082X - pinnedEdge 6) = q11EdgeS002G031082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G031082P06LogArgument_exact : q11EdgeS002G031082P06U ^ 2 + q11EdgeS002G031082Y ^ 2 = q11EdgeS002G031082P06LogArgument := by
  have hBridge1 : q11EdgeS002G031082P06U = N3.frac (11183573945004186369) (8058795039989405000) := rfl
  have hInt2 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11183573945004186369 : Int) * (11183573945004186369 : Int) * (64944177496557835733102512254025000000 : Int) = (125072326183376500159545128935685404161 : Int) * 8058795039989405000 * 8058795039989405000 := rfl
  have hBridge6 : (q11EdgeS002G031082P06U * q11EdgeS002G031082P06U) = N3.frac (125072326183376500159545128935685404161) (64944177496557835733102512254025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P06U ^ 2) = (q11EdgeS002G031082P06U * q11EdgeS002G031082P06U) := pow_two q11EdgeS002G031082P06U
  have hBridge8 : (q11EdgeS002G031082P06U ^ 2) = N3.frac (125072326183376500159545128935685404161) (64944177496557835733102512254025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
  have hInt10 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2597767099862313429324100490161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (314109315600000 : Int) * (314109315600000 : Int) * (2597767099862313429324100490161 : Int) = (98664662146700403360000000000 : Int) * 1611759007997881 * 1611759007997881 := rfl
  have hBridge14 : (q11EdgeS002G031082Y * q11EdgeS002G031082Y) = N3.frac (98664662146700403360000000000) (2597767099862313429324100490161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G031082Y ^ 2) = (q11EdgeS002G031082Y * q11EdgeS002G031082Y) := pow_two q11EdgeS002G031082Y
  have hBridge16 : (q11EdgeS002G031082Y ^ 2) = N3.frac (98664662146700403360000000000) (2597767099862313429324100490161) := hBridge15.trans hBridge14
  have hInt17 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2597767099862313429324100490161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((125072326183376500159545128935685404161 : Int) * 2597767099862313429324100490161 + (98664662146700403360000000000 : Int) * 64944177496557835733102512254025000000) * (64944177496557835733102512254025000000 : Int) = (127538942737044010243545128935685404161 : Int) * 64944177496557835733102512254025000000 * 2597767099862313429324100490161 := rfl
  have hBridge21 : ((q11EdgeS002G031082P06U ^ 2) + (q11EdgeS002G031082Y ^ 2)) = N3.frac (127538942737044010243545128935685404161) (64944177496557835733102512254025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G031082P06LogArgument = N3.frac (127538942737044010243545128935685404161) (64944177496557835733102512254025000000) := rfl
  have hInt23 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (127538942737044010243545128935685404161 : Int) * 64944177496557835733102512254025000000 = (127538942737044010243545128935685404161 : Int) * 64944177496557835733102512254025000000 := rfl
  have hBridge26 : ((q11EdgeS002G031082P06U ^ 2) + (q11EdgeS002G031082Y ^ 2)) = q11EdgeS002G031082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G031082P06AtanArgument_exact : q11EdgeS002G031082P06U / q11EdgeS002G031082Y = q11EdgeS002G031082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G031082P06U = N3.frac (11183573945004186369) (8058795039989405000) := rfl
  have hBridge2 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523515526000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (314109315600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11183573945004186369 : Int) * 1611759007997881 * (523515526000000000 : Int) = (3727857981668062123 : Int) * 8058795039989405000 * (314109315600000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G031082P06U / q11EdgeS002G031082Y) = N3.frac (3727857981668062123) (523515526000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G031082P06AtanArgument = N3.frac (3727857981668062123) (523515526000000000) := rfl
  have hInt10 : (523515526000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (523515526000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3727857981668062123 : Int) * 523515526000000000 = (3727857981668062123 : Int) * 523515526000000000 := rfl
  have hBridge13 : (q11EdgeS002G031082P06U / q11EdgeS002G031082Y) = q11EdgeS002G031082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G031082P06LogK : Int := 1
def q11EdgeS002G031082P06LogDown : Rat := ((1079623731789 : Rat) / 1099511627776)
def q11EdgeS002G031082P06LogUp : Rat := ((539811865895 : Rat) / 549755813888)
def q11EdgeS002G031082P06LogY : Rat := ((-19887895987 : Rat) / 2179135359565)
theorem q11EdgeS002G031082P06LogK_exact : logRed q11EdgeS002G031082P06LogArgument = q11EdgeS002G031082P06LogK := by
  have hBridge1 : q11EdgeS002G031082P06LogArgument = N3.frac (127538942737044010243545128935685404161) (64944177496557835733102512254025000000) := rfl
  have hInt2 : (64944177496557835733102512254025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (26281385314817049079271943401763365441 : Int) * 127538942737044010243545128935685404161 + (-51612018596960413217611342932686927825 : Int) * 64944177496557835733102512254025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G031082P06LogArgument.num = (127538942737044010243545128935685404161 : Int) ∧ q11EdgeS002G031082P06LogArgument.den = (64944177496557835733102512254025000000 : Nat) := N3.canonical hInt2 (26281385314817049079271943401763365441) (-51612018596960413217611342932686927825) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 127538942737044010243545128935685404161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (127538942737044010243545128935685404161 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 127538942737044010243545128935685404161 = 126 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64944177496557835733102512254025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64944177496557835733102512254025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64944177496557835733102512254025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (129888354993115671466205024508050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (127538942737044010243545128935685404161 : Int) * 1 * (129888354993115671466205024508050000000 : Int) = (127538942737044010243545128935685404161 : Int) * 64944177496557835733102512254025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G031082P06LogArgument / pow2z (1 : Int)) = N3.frac (127538942737044010243545128935685404161) (129888354993115671466205024508050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (129888354993115671466205024508050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129888354993115671466205024508049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (127538942737044010243545128935685404161 : Int) * 3 ≤ (4 : Int) * 129888354993115671466205024508050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 136936591761330655134184711225143787517 rfl
  have hBridge42 : (q11EdgeS002G031082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (129888354993115671466205024508050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129888354993115671466205024508049999999 rfl
  have hInt45 : (2 : Int) * 129888354993115671466205024508050000000 ≤ (127538942737044010243545128935685404161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122840118224900687798225337790956212483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G031082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (126 : Int) - 125 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G031082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G031082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 127538942737044010243545128935685404161 : Int) - (Nat.log2 64944177496557835733102512254025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G031082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G031082P06LogDown_exact : rdn (q11EdgeS002G031082P06LogArgument / pow2z q11EdgeS002G031082P06LogK) = q11EdgeS002G031082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G031082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G031082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G031082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P06LogArgument = N3.frac (127538942737044010243545128935685404161) (64944177496557835733102512254025000000) := rfl
  have hInt10 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (129888354993115671466205024508050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (127538942737044010243545128935685404161 : Int) * 1 * (129888354993115671466205024508050000000 : Int) = (127538942737044010243545128935685404161 : Int) * 64944177496557835733102512254025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P06LogArgument / pow2z q11EdgeS002G031082P06LogK) = N3.frac (127538942737044010243545128935685404161) (129888354993115671466205024508050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (129888354993115671466205024508050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1079623731789 : Int) * 129888354993115671466205024508050000000 ≤ (127538942737044010243545128935685404161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35379804948349155828112271904103575936 rfl
  have hInt18 : (127538942737044010243545128935685404161 : Int) * 1099511627776 < ((1079623731789 : Int)+1) * 129888354993115671466205024508050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94508550044766515638092752603946424063 rfl
  have hBridge19 : (rdn (q11EdgeS002G031082P06LogArgument / pow2z q11EdgeS002G031082P06LogK)) = N3.frac (1079623731789) 1099511627776 := root129_rdn_cert (1079623731789 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G031082P06LogDown = N3.frac (1079623731789) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1079623731789 : Int) * 1099511627776 = (1079623731789 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G031082P06LogArgument / pow2z q11EdgeS002G031082P06LogK)) = q11EdgeS002G031082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G031082P06LogUp_exact : rup (q11EdgeS002G031082P06LogArgument / pow2z q11EdgeS002G031082P06LogK) = q11EdgeS002G031082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G031082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G031082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G031082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P06LogArgument = N3.frac (127538942737044010243545128935685404161) (64944177496557835733102512254025000000) := rfl
  have hInt10 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (129888354993115671466205024508050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (127538942737044010243545128935685404161 : Int) * 1 * (129888354993115671466205024508050000000 : Int) = (127538942737044010243545128935685404161 : Int) * 64944177496557835733102512254025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P06LogArgument / pow2z q11EdgeS002G031082P06LogK) = N3.frac (127538942737044010243545128935685404161) (129888354993115671466205024508050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (129888354993115671466205024508050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1079623731790 : Int)-1) * 129888354993115671466205024508050000000 < (127538942737044010243545128935685404161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35379804948349155828112271904103575935 rfl
  have hInt18 : (127538942737044010243545128935685404161 : Int) * 1099511627776 ≤ (1079623731790 : Int) * 129888354993115671466205024508050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94508550044766515638092752603946424064 rfl
  have hBridge19 : (rup (q11EdgeS002G031082P06LogArgument / pow2z q11EdgeS002G031082P06LogK)) = N3.frac (1079623731790) 1099511627776 := root129_rup_cert (1079623731790 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G031082P06LogUp = N3.frac (539811865895) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1079623731790 : Int) * 549755813888 = (539811865895 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G031082P06LogArgument / pow2z q11EdgeS002G031082P06LogK)) = q11EdgeS002G031082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G031082P06LogY_exact : logCoordinate q11EdgeS002G031082P06LogDown = q11EdgeS002G031082P06LogY := by
  have hBridge1 : q11EdgeS002G031082P06LogDown = N3.frac (1079623731789) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1079623731789 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-19887895987 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G031082P06LogDown - (1 : Rat)) = N3.frac (-19887895987) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1079623731789 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2179135359565 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G031082P06LogDown + (1 : Rat)) = N3.frac (2179135359565) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-19887895987 : Int) * 1099511627776 * (2179135359565 : Int) = (-19887895987 : Int) * 1099511627776 * (2179135359565 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G031082P06LogDown - (1 : Rat)) / (q11EdgeS002G031082P06LogDown + (1 : Rat))) = N3.frac (-19887895987) (2179135359565) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G031082P06LogDown = ((q11EdgeS002G031082P06LogDown - (1 : Rat)) / (q11EdgeS002G031082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G031082P06LogDown = N3.frac (-19887895987) (2179135359565) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G031082P06LogY = N3.frac (-19887895987) (2179135359565) := rfl
  have hInt23 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-19887895987 : Int) * 2179135359565 = (-19887895987 : Int) * 2179135359565 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G031082P06LogDown = q11EdgeS002G031082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G031082P06LogH0 : Rat := ((1673352245947839659442248085474589846922379049701397714913617068603928102438302514252624495650442013370398799228967941228510812 : Rat) / 1673305785325037404300361356786891542452170611454937210974162233170017745261721087381598622773051869960822238931360276923828125)
def q11EdgeS002G031082P06LogH1 : Rat := ((117464692812707027966922540756507778247721496836323661766247056264531115778357901868668883966058637223 : Rat) / 352376467063673744659288494731887359174234914121321003470707706572577267878419122838082091164395703125)
def q11EdgeS002G031082P06LogH2 : Rat := ((14842064560571273852580896282865562185911760235042274164170092198653909229792 : Rat) / 74205907628626677921927786916635116273990055875080929342817224125319800578125)
def q11EdgeS002G031082P06LogH3 : Rat := ((2232544694084902468396833230481589577945952164322143 : Rat) / 15626800429874501505644146022318925640591046907733125)
def q11EdgeS002G031082P06LogH4 : Rat := ((52238499824032407783218996 : Rat) / 470114460615341701861933275)
def q11EdgeS002G031082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G031082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G031082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G031082P06LogP1 : Rat := ((395528406789730704169 : Rat) / 4748630915306481836989225)
def q11EdgeS002G031082P06LogP2 : Rat := ((156442720577622689802118834335264593980561 : Rat) / 22549495569804475477119979830186039885412766100625)
def q11EdgeS002G031082P06LogP3 : Rat := ((61877540023918121650744591208624436753174450148968317227658809 : Rat) / 107079231787340083581425377946082418865786516414258195299880554293390765625)
def q11EdgeS002G031082P06LogP4 : Rat := ((24474324821728129786367436187511167619985928930293363619802363948698419114845874721 : Rat) / 508479750452631666175019472917586376874797855874922082930314150898379895928454722710075167625390625)
def q11EdgeS002G031082P06LogP5 : Rat := ((9680290703992487115287223893216388152866215340311098676910986014874639161031341682657147051320086411849 : Rat) / 2414582662806691781097202535046019541778023970353444748880464982929318535731199260290907103568617416970883461661414541015625)
def q11EdgeS002G031082P06LogP6 : Rat := ((3828829959411589058909705487890431029059398363059861860141185231994615524446963784683804069039904050100488305737439315298481 : Rat) / 11465961880166902990653917922707629748341897284618317383379486735147439492868869113240518045683538181503807458370089838272380504296453854023681640625)
theorem q11EdgeS002G031082P06LogH6_exact : hsum (q11EdgeS002G031082P06LogY ^ 2) 6 0 = q11EdgeS002G031082P06LogH6 := by
  have hBridge1 : q11EdgeS002G031082P06LogY = N3.frac (-19887895987) (2179135359565) := rfl
  have hInt2 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19887895987 : Int) * (-19887895987 : Int) * (4748630915306481836989225 : Int) = (395528406789730704169 : Int) * 2179135359565 * 2179135359565 := rfl
  have hBridge6 : (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogY) = N3.frac (395528406789730704169) (4748630915306481836989225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P06LogY ^ 2) = (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogY) := pow_two q11EdgeS002G031082P06LogY
  have hBridge8 : (q11EdgeS002G031082P06LogY ^ 2) = N3.frac (395528406789730704169) (4748630915306481836989225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G031082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G031082P06LogH5_exact : hsum (q11EdgeS002G031082P06LogY ^ 2) 5 1 = q11EdgeS002G031082P06LogH5 := by
  have hBridge1 : q11EdgeS002G031082P06LogY = N3.frac (-19887895987) (2179135359565) := rfl
  have hInt2 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19887895987 : Int) * (-19887895987 : Int) * (4748630915306481836989225 : Int) = (395528406789730704169 : Int) * 2179135359565 * 2179135359565 := rfl
  have hBridge6 : (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogY) = N3.frac (395528406789730704169) (4748630915306481836989225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P06LogY ^ 2) = (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogY) := pow_two q11EdgeS002G031082P06LogY
  have hBridge8 : (q11EdgeS002G031082P06LogY ^ 2) = N3.frac (395528406789730704169) (4748630915306481836989225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (395528406789730704169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4748630915306481836989225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G031082P06LogY ^ 2) * q11EdgeS002G031082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G031082P06LogY ^ 2) * q11EdgeS002G031082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G031082P06LogY ^ 2) * q11EdgeS002G031082P06LogH6)) = q11EdgeS002G031082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P06LogY ^ 2) 5 0 q11EdgeS002G031082P06LogH6 q11EdgeS002G031082P06LogH5 q11EdgeS002G031082P06LogH6_exact hBridge32
theorem q11EdgeS002G031082P06LogH4_exact : hsum (q11EdgeS002G031082P06LogY ^ 2) 4 2 = q11EdgeS002G031082P06LogH4 := by
  have hBridge1 : q11EdgeS002G031082P06LogY = N3.frac (-19887895987) (2179135359565) := rfl
  have hInt2 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19887895987 : Int) * (-19887895987 : Int) * (4748630915306481836989225 : Int) = (395528406789730704169 : Int) * 2179135359565 * 2179135359565 := rfl
  have hBridge6 : (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogY) = N3.frac (395528406789730704169) (4748630915306481836989225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P06LogY ^ 2) = (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogY) := pow_two q11EdgeS002G031082P06LogY
  have hBridge8 : (q11EdgeS002G031082P06LogY ^ 2) = N3.frac (395528406789730704169) (4748630915306481836989225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P06LogH4 = N3.frac (52238499824032407783218996) (470114460615341701861933275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52234940068371300206881475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (395528406789730704169 : Int) * (1 : Int) * (52234940068371300206881475 : Int) = (395528406789730704169 : Int) * 4748630915306481836989225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G031082P06LogY ^ 2) * q11EdgeS002G031082P06LogH5) = N3.frac (395528406789730704169) (52234940068371300206881475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52234940068371300206881475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (470114460615341701861933275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52234940068371300206881475 + (395528406789730704169 : Int) * 9) * (470114460615341701861933275 : Int) = (52238499824032407783218996 : Int) * 9 * 52234940068371300206881475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G031082P06LogY ^ 2) * q11EdgeS002G031082P06LogH5)) = N3.frac (52238499824032407783218996) (470114460615341701861933275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (470114460615341701861933275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (470114460615341701861933275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52238499824032407783218996 : Int) * 470114460615341701861933275 = (52238499824032407783218996 : Int) * 470114460615341701861933275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G031082P06LogY ^ 2) * q11EdgeS002G031082P06LogH5)) = q11EdgeS002G031082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P06LogY ^ 2) 4 1 q11EdgeS002G031082P06LogH5 q11EdgeS002G031082P06LogH4 q11EdgeS002G031082P06LogH5_exact hBridge32
theorem q11EdgeS002G031082P06LogH3_exact : hsum (q11EdgeS002G031082P06LogY ^ 2) 3 3 = q11EdgeS002G031082P06LogH3 := by
  have hBridge1 : q11EdgeS002G031082P06LogY = N3.frac (-19887895987) (2179135359565) := rfl
  have hInt2 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19887895987 : Int) * (-19887895987 : Int) * (4748630915306481836989225 : Int) = (395528406789730704169 : Int) * 2179135359565 * 2179135359565 := rfl
  have hBridge6 : (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogY) = N3.frac (395528406789730704169) (4748630915306481836989225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P06LogY ^ 2) = (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogY) := pow_two q11EdgeS002G031082P06LogY
  have hBridge8 : (q11EdgeS002G031082P06LogY ^ 2) = N3.frac (395528406789730704169) (4748630915306481836989225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P06LogH3 = N3.frac (2232544694084902468396833230481589577945952164322143) (15626800429874501505644146022318925640591046907733125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P06LogH4 = N3.frac (52238499824032407783218996) (470114460615341701861933275) := rfl
  have hInt19 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (470114460615341701861933275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2232400061410643072234878003188417948655863843961875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (395528406789730704169 : Int) * (52238499824032407783218996 : Int) * (2232400061410643072234878003188417948655863843961875 : Int) = (20661810608485165993603899024518470012617194324 : Int) * 4748630915306481836989225 * 470114460615341701861933275 := rfl
  have hBridge23 : ((q11EdgeS002G031082P06LogY ^ 2) * q11EdgeS002G031082P06LogH4) = N3.frac (20661810608485165993603899024518470012617194324) (2232400061410643072234878003188417948655863843961875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2232400061410643072234878003188417948655863843961875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15626800429874501505644146022318925640591046907733125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2232400061410643072234878003188417948655863843961875 + (20661810608485165993603899024518470012617194324 : Int) * 7) * (15626800429874501505644146022318925640591046907733125 : Int) = (2232544694084902468396833230481589577945952164322143 : Int) * 7 * 2232400061410643072234878003188417948655863843961875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G031082P06LogY ^ 2) * q11EdgeS002G031082P06LogH4)) = N3.frac (2232544694084902468396833230481589577945952164322143) (15626800429874501505644146022318925640591046907733125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15626800429874501505644146022318925640591046907733125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15626800429874501505644146022318925640591046907733125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2232544694084902468396833230481589577945952164322143 : Int) * 15626800429874501505644146022318925640591046907733125 = (2232544694084902468396833230481589577945952164322143 : Int) * 15626800429874501505644146022318925640591046907733125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G031082P06LogY ^ 2) * q11EdgeS002G031082P06LogH4)) = q11EdgeS002G031082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P06LogY ^ 2) 3 2 q11EdgeS002G031082P06LogH4 q11EdgeS002G031082P06LogH3 q11EdgeS002G031082P06LogH4_exact hBridge32
theorem q11EdgeS002G031082P06LogH2_exact : hsum (q11EdgeS002G031082P06LogY ^ 2) 2 4 = q11EdgeS002G031082P06LogH2 := by
  have hBridge1 : q11EdgeS002G031082P06LogY = N3.frac (-19887895987) (2179135359565) := rfl
  have hInt2 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19887895987 : Int) * (-19887895987 : Int) * (4748630915306481836989225 : Int) = (395528406789730704169 : Int) * 2179135359565 * 2179135359565 := rfl
  have hBridge6 : (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogY) = N3.frac (395528406789730704169) (4748630915306481836989225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P06LogY ^ 2) = (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogY) := pow_two q11EdgeS002G031082P06LogY
  have hBridge8 : (q11EdgeS002G031082P06LogY ^ 2) = N3.frac (395528406789730704169) (4748630915306481836989225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P06LogH2 = N3.frac (14842064560571273852580896282865562185911760235042274164170092198653909229792) (74205907628626677921927786916635116273990055875080929342817224125319800578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P06LogH3 = N3.frac (2232544694084902468396833230481589577945952164322143) (15626800429874501505644146022318925640591046907733125) := rfl
  have hInt19 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15626800429874501505644146022318925640591046907733125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74205907628626677921927786916635116273990055875080929342817224125319800578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (395528406789730704169 : Int) * (2232544694084902468396833230481589577945952164322143 : Int) * (74205907628626677921927786916635116273990055875080929342817224125319800578125 : Int) = (883034845938268195338899538538931113749060026088295606647373589949114167 : Int) * 4748630915306481836989225 * 15626800429874501505644146022318925640591046907733125 := rfl
  have hBridge23 : ((q11EdgeS002G031082P06LogY ^ 2) * q11EdgeS002G031082P06LogH3) = N3.frac (883034845938268195338899538538931113749060026088295606647373589949114167) (74205907628626677921927786916635116273990055875080929342817224125319800578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74205907628626677921927786916635116273990055875080929342817224125319800578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (74205907628626677921927786916635116273990055875080929342817224125319800578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 74205907628626677921927786916635116273990055875080929342817224125319800578125 + (883034845938268195338899538538931113749060026088295606647373589949114167 : Int) * 5) * (74205907628626677921927786916635116273990055875080929342817224125319800578125 : Int) = (14842064560571273852580896282865562185911760235042274164170092198653909229792 : Int) * 5 * 74205907628626677921927786916635116273990055875080929342817224125319800578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G031082P06LogY ^ 2) * q11EdgeS002G031082P06LogH3)) = N3.frac (14842064560571273852580896282865562185911760235042274164170092198653909229792) (74205907628626677921927786916635116273990055875080929342817224125319800578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (74205907628626677921927786916635116273990055875080929342817224125319800578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (74205907628626677921927786916635116273990055875080929342817224125319800578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14842064560571273852580896282865562185911760235042274164170092198653909229792 : Int) * 74205907628626677921927786916635116273990055875080929342817224125319800578125 = (14842064560571273852580896282865562185911760235042274164170092198653909229792 : Int) * 74205907628626677921927786916635116273990055875080929342817224125319800578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G031082P06LogY ^ 2) * q11EdgeS002G031082P06LogH3)) = q11EdgeS002G031082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P06LogY ^ 2) 2 3 q11EdgeS002G031082P06LogH3 q11EdgeS002G031082P06LogH2 q11EdgeS002G031082P06LogH3_exact hBridge32
theorem q11EdgeS002G031082P06LogH1_exact : hsum (q11EdgeS002G031082P06LogY ^ 2) 1 5 = q11EdgeS002G031082P06LogH1 := by
  have hBridge1 : q11EdgeS002G031082P06LogY = N3.frac (-19887895987) (2179135359565) := rfl
  have hInt2 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19887895987 : Int) * (-19887895987 : Int) * (4748630915306481836989225 : Int) = (395528406789730704169 : Int) * 2179135359565 * 2179135359565 := rfl
  have hBridge6 : (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogY) = N3.frac (395528406789730704169) (4748630915306481836989225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P06LogY ^ 2) = (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogY) := pow_two q11EdgeS002G031082P06LogY
  have hBridge8 : (q11EdgeS002G031082P06LogY ^ 2) = N3.frac (395528406789730704169) (4748630915306481836989225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P06LogH1 = N3.frac (117464692812707027966922540756507778247721496836323661766247056264531115778357901868668883966058637223) (352376467063673744659288494731887359174234914121321003470707706572577267878419122838082091164395703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P06LogH2 = N3.frac (14842064560571273852580896282865562185911760235042274164170092198653909229792) (74205907628626677921927786916635116273990055875080929342817224125319800578125) := rfl
  have hInt19 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (74205907628626677921927786916635116273990055875080929342817224125319800578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (352376467063673744659288494731887359174234914121321003470707706572577267878419122838082091164395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (395528406789730704169 : Int) * (14842064560571273852580896282865562185911760235042274164170092198653909229792 : Int) * (352376467063673744659288494731887359174234914121321003470707706572577267878419122838082091164395703125 : Int) = (5870458149113080493042512545325189643192129216660609344487407005359818884860922641520244593402848 : Int) * 4748630915306481836989225 * 74205907628626677921927786916635116273990055875080929342817224125319800578125 := rfl
  have hBridge23 : ((q11EdgeS002G031082P06LogY ^ 2) * q11EdgeS002G031082P06LogH2) = N3.frac (5870458149113080493042512545325189643192129216660609344487407005359818884860922641520244593402848) (352376467063673744659288494731887359174234914121321003470707706572577267878419122838082091164395703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (352376467063673744659288494731887359174234914121321003470707706572577267878419122838082091164395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (352376467063673744659288494731887359174234914121321003470707706572577267878419122838082091164395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 352376467063673744659288494731887359174234914121321003470707706572577267878419122838082091164395703125 + (5870458149113080493042512545325189643192129216660609344487407005359818884860922641520244593402848 : Int) * 3) * (352376467063673744659288494731887359174234914121321003470707706572577267878419122838082091164395703125 : Int) = (117464692812707027966922540756507778247721496836323661766247056264531115778357901868668883966058637223 : Int) * 3 * 352376467063673744659288494731887359174234914121321003470707706572577267878419122838082091164395703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G031082P06LogY ^ 2) * q11EdgeS002G031082P06LogH2)) = N3.frac (117464692812707027966922540756507778247721496836323661766247056264531115778357901868668883966058637223) (352376467063673744659288494731887359174234914121321003470707706572577267878419122838082091164395703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (352376467063673744659288494731887359174234914121321003470707706572577267878419122838082091164395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (352376467063673744659288494731887359174234914121321003470707706572577267878419122838082091164395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (117464692812707027966922540756507778247721496836323661766247056264531115778357901868668883966058637223 : Int) * 352376467063673744659288494731887359174234914121321003470707706572577267878419122838082091164395703125 = (117464692812707027966922540756507778247721496836323661766247056264531115778357901868668883966058637223 : Int) * 352376467063673744659288494731887359174234914121321003470707706572577267878419122838082091164395703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G031082P06LogY ^ 2) * q11EdgeS002G031082P06LogH2)) = q11EdgeS002G031082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P06LogY ^ 2) 1 4 q11EdgeS002G031082P06LogH2 q11EdgeS002G031082P06LogH1 q11EdgeS002G031082P06LogH2_exact hBridge32
theorem q11EdgeS002G031082P06LogH0_exact : hsum (q11EdgeS002G031082P06LogY ^ 2) 0 6 = q11EdgeS002G031082P06LogH0 := by
  have hBridge1 : q11EdgeS002G031082P06LogY = N3.frac (-19887895987) (2179135359565) := rfl
  have hInt2 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19887895987 : Int) * (-19887895987 : Int) * (4748630915306481836989225 : Int) = (395528406789730704169 : Int) * 2179135359565 * 2179135359565 := rfl
  have hBridge6 : (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogY) = N3.frac (395528406789730704169) (4748630915306481836989225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P06LogY ^ 2) = (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogY) := pow_two q11EdgeS002G031082P06LogY
  have hBridge8 : (q11EdgeS002G031082P06LogY ^ 2) = N3.frac (395528406789730704169) (4748630915306481836989225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P06LogH0 = N3.frac (1673352245947839659442248085474589846922379049701397714913617068603928102438302514252624495650442013370398799228967941228510812) (1673305785325037404300361356786891542452170611454937210974162233170017745261721087381598622773051869960822238931360276923828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P06LogH1 = N3.frac (117464692812707027966922540756507778247721496836323661766247056264531115778357901868668883966058637223) (352376467063673744659288494731887359174234914121321003470707706572577267878419122838082091164395703125) := rfl
  have hInt19 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (352376467063673744659288494731887359174234914121321003470707706572577267878419122838082091164395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1673305785325037404300361356786891542452170611454937210974162233170017745261721087381598622773051869960822238931360276923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (395528406789730704169 : Int) * (117464692812707027966922540756507778247721496836323661766247056264531115778357901868668883966058637223 : Int) * (1673305785325037404300361356786891542452170611454937210974162233170017745261721087381598622773051869960822238931360276923828125 : Int) = (46460622802255141886728687698304470208438246460503939454835433910357176581426871025872877390143409576560297607664304682687 : Int) * 4748630915306481836989225 * 352376467063673744659288494731887359174234914121321003470707706572577267878419122838082091164395703125 := rfl
  have hBridge23 : ((q11EdgeS002G031082P06LogY ^ 2) * q11EdgeS002G031082P06LogH1) = N3.frac (46460622802255141886728687698304470208438246460503939454835433910357176581426871025872877390143409576560297607664304682687) (1673305785325037404300361356786891542452170611454937210974162233170017745261721087381598622773051869960822238931360276923828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1673305785325037404300361356786891542452170611454937210974162233170017745261721087381598622773051869960822238931360276923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1673305785325037404300361356786891542452170611454937210974162233170017745261721087381598622773051869960822238931360276923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1673305785325037404300361356786891542452170611454937210974162233170017745261721087381598622773051869960822238931360276923828125 + (46460622802255141886728687698304470208438246460503939454835433910357176581426871025872877390143409576560297607664304682687 : Int) * 1) * (1673305785325037404300361356786891542452170611454937210974162233170017745261721087381598622773051869960822238931360276923828125 : Int) = (1673352245947839659442248085474589846922379049701397714913617068603928102438302514252624495650442013370398799228967941228510812 : Int) * 1 * 1673305785325037404300361356786891542452170611454937210974162233170017745261721087381598622773051869960822238931360276923828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G031082P06LogY ^ 2) * q11EdgeS002G031082P06LogH1)) = N3.frac (1673352245947839659442248085474589846922379049701397714913617068603928102438302514252624495650442013370398799228967941228510812) (1673305785325037404300361356786891542452170611454937210974162233170017745261721087381598622773051869960822238931360276923828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1673305785325037404300361356786891542452170611454937210974162233170017745261721087381598622773051869960822238931360276923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1673305785325037404300361356786891542452170611454937210974162233170017745261721087381598622773051869960822238931360276923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1673352245947839659442248085474589846922379049701397714913617068603928102438302514252624495650442013370398799228967941228510812 : Int) * 1673305785325037404300361356786891542452170611454937210974162233170017745261721087381598622773051869960822238931360276923828125 = (1673352245947839659442248085474589846922379049701397714913617068603928102438302514252624495650442013370398799228967941228510812 : Int) * 1673305785325037404300361356786891542452170611454937210974162233170017745261721087381598622773051869960822238931360276923828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G031082P06LogY ^ 2) * q11EdgeS002G031082P06LogH1)) = q11EdgeS002G031082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P06LogY ^ 2) 0 5 q11EdgeS002G031082P06LogH1 q11EdgeS002G031082P06LogH0 q11EdgeS002G031082P06LogH1_exact hBridge32
theorem q11EdgeS002G031082P06LogP0_exact : (q11EdgeS002G031082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G031082P06LogP0 := by
  have hBridge1 : q11EdgeS002G031082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G031082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G031082P06LogP1_exact : (q11EdgeS002G031082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G031082P06LogP1 := by
  have hBridge1 : q11EdgeS002G031082P06LogP1 = N3.frac (395528406789730704169) (4748630915306481836989225) := rfl
  have hBridge2 : q11EdgeS002G031082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G031082P06LogY = N3.frac (-19887895987) (2179135359565) := rfl
  have hInt4 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19887895987 : Int) * (-19887895987 : Int) * (4748630915306481836989225 : Int) = (395528406789730704169 : Int) * 2179135359565 * 2179135359565 := rfl
  have hBridge8 : (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogY) = N3.frac (395528406789730704169) (4748630915306481836989225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P06LogY ^ 2) = (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogY) := pow_two q11EdgeS002G031082P06LogY
  have hBridge10 : (q11EdgeS002G031082P06LogY ^ 2) = N3.frac (395528406789730704169) (4748630915306481836989225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (395528406789730704169 : Int) * (4748630915306481836989225 : Int) = (395528406789730704169 : Int) * 1 * 4748630915306481836989225 := rfl
  have hBridge15 : (q11EdgeS002G031082P06LogP0 * (q11EdgeS002G031082P06LogY ^ 2)) = N3.frac (395528406789730704169) (4748630915306481836989225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (395528406789730704169 : Int) * 4748630915306481836989225 = (395528406789730704169 : Int) * 4748630915306481836989225 := rfl
  have hBridge19 : (q11EdgeS002G031082P06LogP0 * (q11EdgeS002G031082P06LogY ^ 2)) = q11EdgeS002G031082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P06LogY ^ 2) 0 q11EdgeS002G031082P06LogP0 q11EdgeS002G031082P06LogP1 q11EdgeS002G031082P06LogP0_exact hBridge19
theorem q11EdgeS002G031082P06LogP2_exact : (q11EdgeS002G031082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G031082P06LogP2 := by
  have hBridge1 : q11EdgeS002G031082P06LogP2 = N3.frac (156442720577622689802118834335264593980561) (22549495569804475477119979830186039885412766100625) := rfl
  have hBridge2 : q11EdgeS002G031082P06LogP1 = N3.frac (395528406789730704169) (4748630915306481836989225) := rfl
  have hBridge3 : q11EdgeS002G031082P06LogY = N3.frac (-19887895987) (2179135359565) := rfl
  have hInt4 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19887895987 : Int) * (-19887895987 : Int) * (4748630915306481836989225 : Int) = (395528406789730704169 : Int) * 2179135359565 * 2179135359565 := rfl
  have hBridge8 : (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogY) = N3.frac (395528406789730704169) (4748630915306481836989225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P06LogY ^ 2) = (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogY) := pow_two q11EdgeS002G031082P06LogY
  have hBridge10 : (q11EdgeS002G031082P06LogY ^ 2) = N3.frac (395528406789730704169) (4748630915306481836989225) := hBridge9.trans hBridge8
  have hInt11 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22549495569804475477119979830186039885412766100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (395528406789730704169 : Int) * (395528406789730704169 : Int) * (22549495569804475477119979830186039885412766100625 : Int) = (156442720577622689802118834335264593980561 : Int) * 4748630915306481836989225 * 4748630915306481836989225 := rfl
  have hBridge15 : (q11EdgeS002G031082P06LogP1 * (q11EdgeS002G031082P06LogY ^ 2)) = N3.frac (156442720577622689802118834335264593980561) (22549495569804475477119979830186039885412766100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22549495569804475477119979830186039885412766100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22549495569804475477119979830186039885412766100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (156442720577622689802118834335264593980561 : Int) * 22549495569804475477119979830186039885412766100625 = (156442720577622689802118834335264593980561 : Int) * 22549495569804475477119979830186039885412766100625 := rfl
  have hBridge19 : (q11EdgeS002G031082P06LogP1 * (q11EdgeS002G031082P06LogY ^ 2)) = q11EdgeS002G031082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P06LogY ^ 2) 1 q11EdgeS002G031082P06LogP1 q11EdgeS002G031082P06LogP2 q11EdgeS002G031082P06LogP1_exact hBridge19
theorem q11EdgeS002G031082P06LogP3_exact : (q11EdgeS002G031082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G031082P06LogP3 := by
  have hBridge1 : q11EdgeS002G031082P06LogP3 = N3.frac (61877540023918121650744591208624436753174450148968317227658809) (107079231787340083581425377946082418865786516414258195299880554293390765625) := rfl
  have hBridge2 : q11EdgeS002G031082P06LogP2 = N3.frac (156442720577622689802118834335264593980561) (22549495569804475477119979830186039885412766100625) := rfl
  have hBridge3 : q11EdgeS002G031082P06LogY = N3.frac (-19887895987) (2179135359565) := rfl
  have hInt4 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19887895987 : Int) * (-19887895987 : Int) * (4748630915306481836989225 : Int) = (395528406789730704169 : Int) * 2179135359565 * 2179135359565 := rfl
  have hBridge8 : (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogY) = N3.frac (395528406789730704169) (4748630915306481836989225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P06LogY ^ 2) = (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogY) := pow_two q11EdgeS002G031082P06LogY
  have hBridge10 : (q11EdgeS002G031082P06LogY ^ 2) = N3.frac (395528406789730704169) (4748630915306481836989225) := hBridge9.trans hBridge8
  have hInt11 : (22549495569804475477119979830186039885412766100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (107079231787340083581425377946082418865786516414258195299880554293390765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (156442720577622689802118834335264593980561 : Int) * (395528406789730704169 : Int) * (107079231787340083581425377946082418865786516414258195299880554293390765625 : Int) = (61877540023918121650744591208624436753174450148968317227658809 : Int) * 22549495569804475477119979830186039885412766100625 * 4748630915306481836989225 := rfl
  have hBridge15 : (q11EdgeS002G031082P06LogP2 * (q11EdgeS002G031082P06LogY ^ 2)) = N3.frac (61877540023918121650744591208624436753174450148968317227658809) (107079231787340083581425377946082418865786516414258195299880554293390765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (107079231787340083581425377946082418865786516414258195299880554293390765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (107079231787340083581425377946082418865786516414258195299880554293390765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61877540023918121650744591208624436753174450148968317227658809 : Int) * 107079231787340083581425377946082418865786516414258195299880554293390765625 = (61877540023918121650744591208624436753174450148968317227658809 : Int) * 107079231787340083581425377946082418865786516414258195299880554293390765625 := rfl
  have hBridge19 : (q11EdgeS002G031082P06LogP2 * (q11EdgeS002G031082P06LogY ^ 2)) = q11EdgeS002G031082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P06LogY ^ 2) 2 q11EdgeS002G031082P06LogP2 q11EdgeS002G031082P06LogP3 q11EdgeS002G031082P06LogP2_exact hBridge19
theorem q11EdgeS002G031082P06LogP4_exact : (q11EdgeS002G031082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G031082P06LogP4 := by
  have hBridge1 : q11EdgeS002G031082P06LogP4 = N3.frac (24474324821728129786367436187511167619985928930293363619802363948698419114845874721) (508479750452631666175019472917586376874797855874922082930314150898379895928454722710075167625390625) := rfl
  have hBridge2 : q11EdgeS002G031082P06LogP3 = N3.frac (61877540023918121650744591208624436753174450148968317227658809) (107079231787340083581425377946082418865786516414258195299880554293390765625) := rfl
  have hBridge3 : q11EdgeS002G031082P06LogY = N3.frac (-19887895987) (2179135359565) := rfl
  have hInt4 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19887895987 : Int) * (-19887895987 : Int) * (4748630915306481836989225 : Int) = (395528406789730704169 : Int) * 2179135359565 * 2179135359565 := rfl
  have hBridge8 : (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogY) = N3.frac (395528406789730704169) (4748630915306481836989225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P06LogY ^ 2) = (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogY) := pow_two q11EdgeS002G031082P06LogY
  have hBridge10 : (q11EdgeS002G031082P06LogY ^ 2) = N3.frac (395528406789730704169) (4748630915306481836989225) := hBridge9.trans hBridge8
  have hInt11 : (107079231787340083581425377946082418865786516414258195299880554293390765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (508479750452631666175019472917586376874797855874922082930314150898379895928454722710075167625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61877540023918121650744591208624436753174450148968317227658809 : Int) * (395528406789730704169 : Int) * (508479750452631666175019472917586376874797855874922082930314150898379895928454722710075167625390625 : Int) = (24474324821728129786367436187511167619985928930293363619802363948698419114845874721 : Int) * 107079231787340083581425377946082418865786516414258195299880554293390765625 * 4748630915306481836989225 := rfl
  have hBridge15 : (q11EdgeS002G031082P06LogP3 * (q11EdgeS002G031082P06LogY ^ 2)) = N3.frac (24474324821728129786367436187511167619985928930293363619802363948698419114845874721) (508479750452631666175019472917586376874797855874922082930314150898379895928454722710075167625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (508479750452631666175019472917586376874797855874922082930314150898379895928454722710075167625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (508479750452631666175019472917586376874797855874922082930314150898379895928454722710075167625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24474324821728129786367436187511167619985928930293363619802363948698419114845874721 : Int) * 508479750452631666175019472917586376874797855874922082930314150898379895928454722710075167625390625 = (24474324821728129786367436187511167619985928930293363619802363948698419114845874721 : Int) * 508479750452631666175019472917586376874797855874922082930314150898379895928454722710075167625390625 := rfl
  have hBridge19 : (q11EdgeS002G031082P06LogP3 * (q11EdgeS002G031082P06LogY ^ 2)) = q11EdgeS002G031082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P06LogY ^ 2) 3 q11EdgeS002G031082P06LogP3 q11EdgeS002G031082P06LogP4 q11EdgeS002G031082P06LogP3_exact hBridge19
theorem q11EdgeS002G031082P06LogP5_exact : (q11EdgeS002G031082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G031082P06LogP5 := by
  have hBridge1 : q11EdgeS002G031082P06LogP5 = N3.frac (9680290703992487115287223893216388152866215340311098676910986014874639161031341682657147051320086411849) (2414582662806691781097202535046019541778023970353444748880464982929318535731199260290907103568617416970883461661414541015625) := rfl
  have hBridge2 : q11EdgeS002G031082P06LogP4 = N3.frac (24474324821728129786367436187511167619985928930293363619802363948698419114845874721) (508479750452631666175019472917586376874797855874922082930314150898379895928454722710075167625390625) := rfl
  have hBridge3 : q11EdgeS002G031082P06LogY = N3.frac (-19887895987) (2179135359565) := rfl
  have hInt4 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19887895987 : Int) * (-19887895987 : Int) * (4748630915306481836989225 : Int) = (395528406789730704169 : Int) * 2179135359565 * 2179135359565 := rfl
  have hBridge8 : (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogY) = N3.frac (395528406789730704169) (4748630915306481836989225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P06LogY ^ 2) = (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogY) := pow_two q11EdgeS002G031082P06LogY
  have hBridge10 : (q11EdgeS002G031082P06LogY ^ 2) = N3.frac (395528406789730704169) (4748630915306481836989225) := hBridge9.trans hBridge8
  have hInt11 : (508479750452631666175019472917586376874797855874922082930314150898379895928454722710075167625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2414582662806691781097202535046019541778023970353444748880464982929318535731199260290907103568617416970883461661414541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24474324821728129786367436187511167619985928930293363619802363948698419114845874721 : Int) * (395528406789730704169 : Int) * (2414582662806691781097202535046019541778023970353444748880464982929318535731199260290907103568617416970883461661414541015625 : Int) = (9680290703992487115287223893216388152866215340311098676910986014874639161031341682657147051320086411849 : Int) * 508479750452631666175019472917586376874797855874922082930314150898379895928454722710075167625390625 * 4748630915306481836989225 := rfl
  have hBridge15 : (q11EdgeS002G031082P06LogP4 * (q11EdgeS002G031082P06LogY ^ 2)) = N3.frac (9680290703992487115287223893216388152866215340311098676910986014874639161031341682657147051320086411849) (2414582662806691781097202535046019541778023970353444748880464982929318535731199260290907103568617416970883461661414541015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2414582662806691781097202535046019541778023970353444748880464982929318535731199260290907103568617416970883461661414541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2414582662806691781097202535046019541778023970353444748880464982929318535731199260290907103568617416970883461661414541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9680290703992487115287223893216388152866215340311098676910986014874639161031341682657147051320086411849 : Int) * 2414582662806691781097202535046019541778023970353444748880464982929318535731199260290907103568617416970883461661414541015625 = (9680290703992487115287223893216388152866215340311098676910986014874639161031341682657147051320086411849 : Int) * 2414582662806691781097202535046019541778023970353444748880464982929318535731199260290907103568617416970883461661414541015625 := rfl
  have hBridge19 : (q11EdgeS002G031082P06LogP4 * (q11EdgeS002G031082P06LogY ^ 2)) = q11EdgeS002G031082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P06LogY ^ 2) 4 q11EdgeS002G031082P06LogP4 q11EdgeS002G031082P06LogP5 q11EdgeS002G031082P06LogP4_exact hBridge19
theorem q11EdgeS002G031082P06LogP6_exact : (q11EdgeS002G031082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G031082P06LogP6 := by
  have hBridge1 : q11EdgeS002G031082P06LogP6 = N3.frac (3828829959411589058909705487890431029059398363059861860141185231994615524446963784683804069039904050100488305737439315298481) (11465961880166902990653917922707629748341897284618317383379486735147439492868869113240518045683538181503807458370089838272380504296453854023681640625) := rfl
  have hBridge2 : q11EdgeS002G031082P06LogP5 = N3.frac (9680290703992487115287223893216388152866215340311098676910986014874639161031341682657147051320086411849) (2414582662806691781097202535046019541778023970353444748880464982929318535731199260290907103568617416970883461661414541015625) := rfl
  have hBridge3 : q11EdgeS002G031082P06LogY = N3.frac (-19887895987) (2179135359565) := rfl
  have hInt4 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19887895987 : Int) * (-19887895987 : Int) * (4748630915306481836989225 : Int) = (395528406789730704169 : Int) * 2179135359565 * 2179135359565 := rfl
  have hBridge8 : (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogY) = N3.frac (395528406789730704169) (4748630915306481836989225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P06LogY ^ 2) = (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogY) := pow_two q11EdgeS002G031082P06LogY
  have hBridge10 : (q11EdgeS002G031082P06LogY ^ 2) = N3.frac (395528406789730704169) (4748630915306481836989225) := hBridge9.trans hBridge8
  have hInt11 : (2414582662806691781097202535046019541778023970353444748880464982929318535731199260290907103568617416970883461661414541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11465961880166902990653917922707629748341897284618317383379486735147439492868869113240518045683538181503807458370089838272380504296453854023681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9680290703992487115287223893216388152866215340311098676910986014874639161031341682657147051320086411849 : Int) * (395528406789730704169 : Int) * (11465961880166902990653917922707629748341897284618317383379486735147439492868869113240518045683538181503807458370089838272380504296453854023681640625 : Int) = (3828829959411589058909705487890431029059398363059861860141185231994615524446963784683804069039904050100488305737439315298481 : Int) * 2414582662806691781097202535046019541778023970353444748880464982929318535731199260290907103568617416970883461661414541015625 * 4748630915306481836989225 := rfl
  have hBridge15 : (q11EdgeS002G031082P06LogP5 * (q11EdgeS002G031082P06LogY ^ 2)) = N3.frac (3828829959411589058909705487890431029059398363059861860141185231994615524446963784683804069039904050100488305737439315298481) (11465961880166902990653917922707629748341897284618317383379486735147439492868869113240518045683538181503807458370089838272380504296453854023681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11465961880166902990653917922707629748341897284618317383379486735147439492868869113240518045683538181503807458370089838272380504296453854023681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11465961880166902990653917922707629748341897284618317383379486735147439492868869113240518045683538181503807458370089838272380504296453854023681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3828829959411589058909705487890431029059398363059861860141185231994615524446963784683804069039904050100488305737439315298481 : Int) * 11465961880166902990653917922707629748341897284618317383379486735147439492868869113240518045683538181503807458370089838272380504296453854023681640625 = (3828829959411589058909705487890431029059398363059861860141185231994615524446963784683804069039904050100488305737439315298481 : Int) * 11465961880166902990653917922707629748341897284618317383379486735147439492868869113240518045683538181503807458370089838272380504296453854023681640625 := rfl
  have hBridge19 : (q11EdgeS002G031082P06LogP5 * (q11EdgeS002G031082P06LogY ^ 2)) = q11EdgeS002G031082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P06LogY ^ 2) 5 q11EdgeS002G031082P06LogP5 q11EdgeS002G031082P06LogP6 q11EdgeS002G031082P06LogP5_exact hBridge19
def q11EdgeS002G031082P06LogPositive : QI := ⟨((742053424517 : Rat) / 1099511627776), ((742053424519 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G031082P06LogPositive_exact : logPos q11EdgeS002G031082P06LogArgument q11EdgeS002G031082P06LogK = q11EdgeS002G031082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G031082P06LogArgument q11EdgeS002G031082P06LogK q11EdgeS002G031082P06LogDown q11EdgeS002G031082P06LogUp q11EdgeS002G031082P06LogY q11EdgeS002G031082P06LogH0 q11EdgeS002G031082P06LogP6 q11EdgeS002G031082P06LogPositive
    q11EdgeS002G031082P06LogDown_exact q11EdgeS002G031082P06LogUp_exact q11EdgeS002G031082P06LogY_exact q11EdgeS002G031082P06LogH0_exact q11EdgeS002G031082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P06LogDown = N3.frac (1079623731789) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G031082P06LogUp = N3.frac (539811865895) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G031082P06LogY = N3.frac (-19887895987) (2179135359565) := rfl
  have hBridge7 : q11EdgeS002G031082P06LogH0 = N3.frac (1673352245947839659442248085474589846922379049701397714913617068603928102438302514252624495650442013370398799228967941228510812) (1673305785325037404300361356786891542452170611454937210974162233170017745261721087381598622773051869960822238931360276923828125) := rfl
  have hBridge8 : q11EdgeS002G031082P06LogP6 = N3.frac (3828829959411589058909705487890431029059398363059861860141185231994615524446963784683804069039904050100488305737439315298481) (11465961880166902990653917922707629748341897284618317383379486735147439492868869113240518045683538181503807458370089838272380504296453854023681640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1079623731789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1079623731788 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G031082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2179135359565 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2179135359564 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-19887895987 : Int) * 1 < (0 : Int) * 2179135359565 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19887895986 rfl
  have hBridge16 : q11EdgeS002G031082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G031082P06LogY) = N3.frac (19887895987) (2179135359565) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-19887895987) (2179135359565))
  have hInt18 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1673305785325037404300361356786891542452170611454937210974162233170017745261721087381598622773051869960822238931360276923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3646359804166470084417142222481234154440168267207580507030679281903589989098331156782042699201063184039471992096738118408964173288134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-19887895987 : Int) * (1673352245947839659442248085474589846922379049701397714913617068603928102438302514252624495650442013370398799228967941228510812 : Int) * (3646359804166470084417142222481234154440168267207580507030679281903589989098331156782042699201063184039471992096738118408964173288134765625 : Int) = (-33279455417023477374340932357368528407078526603049301162721494950342765400919241488296781011264324672485354623775410212510152027960911444 : Int) * 2179135359565 * 1673305785325037404300361356786891542452170611454937210974162233170017745261721087381598622773051869960822238931360276923828125 := rfl
  have hBridge22 : (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogH0) = N3.frac (-33279455417023477374340932357368528407078526603049301162721494950342765400919241488296781011264324672485354623775410212510152027960911444) (3646359804166470084417142222481234154440168267207580507030679281903589989098331156782042699201063184039471992096738118408964173288134765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3646359804166470084417142222481234154440168267207580507030679281903589989098331156782042699201063184039471992096738118408964173288134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3646359804166470084417142222481234154440168267207580507030679281903589989098331156782042699201063184039471992096738118408964173288134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-33279455417023477374340932357368528407078526603049301162721494950342765400919241488296781011264324672485354623775410212510152027960911444 : Int) * (3646359804166470084417142222481234154440168267207580507030679281903589989098331156782042699201063184039471992096738118408964173288134765625 : Int) = (-66558910834046954748681864714737056814157053206098602325442989900685530801838482976593562022528649344970709247550820425020304055921822888 : Int) * 1 * 3646359804166470084417142222481234154440168267207580507030679281903589989098331156782042699201063184039471992096738118408964173288134765625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogH0)) = N3.frac (-66558910834046954748681864714737056814157053206098602325442989900685530801838482976593562022528649344970709247550820425020304055921822888) (3646359804166470084417142222481234154440168267207580507030679281903589989098331156782042699201063184039471992096738118408964173288134765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11465961880166902990653917922707629748341897284618317383379486735147439492868869113240518045683538181503807458370089838272380504296453854023681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24985882964496087590751099266975488630021910801871034195015947781440663482581884348476298993807468071352705698211834488565036588638548996542325513968448486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19887895987 : Int) * (3828829959411589058909705487890431029059398363059861860141185231994615524446963784683804069039904050100488305737439315298481 : Int) * (24985882964496087590751099266975488630021910801871034195015947781440663482581884348476298993807468071352705698211834488565036588638548996542325513968448486328125 : Int) = (76147371984687114925983438367967980358530689089332595729076233028809378094256671447747359008552978700858548322416048434380687987095747 : Int) * 2179135359565 * 11465961880166902990653917922707629748341897284618317383379486735147439492868869113240518045683538181503807458370089838272380504296453854023681640625 := rfl
  have hBridge32 : ((-q11EdgeS002G031082P06LogY) * q11EdgeS002G031082P06LogP6) = N3.frac (76147371984687114925983438367967980358530689089332595729076233028809378094256671447747359008552978700858548322416048434380687987095747) (24985882964496087590751099266975488630021910801871034195015947781440663482581884348476298993807468071352705698211834488565036588638548996542325513968448486328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2179135359565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-19887895987 : Int) * (-19887895987 : Int) * (4748630915306481836989225 : Int) = (395528406789730704169 : Int) * 2179135359565 * 2179135359565 := rfl
  have hBridge37 : (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogY) = N3.frac (395528406789730704169) (4748630915306481836989225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G031082P06LogY ^ 2) = (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogY) := pow_two q11EdgeS002G031082P06LogY
  have hBridge39 : (q11EdgeS002G031082P06LogY ^ 2) = N3.frac (395528406789730704169) (4748630915306481836989225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4748630915306481836989225 - (395528406789730704169 : Int) * 1) * (4748630915306481836989225 : Int) = (4748235386899692106285056 : Int) * 1 * 4748630915306481836989225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G031082P06LogY ^ 2)) = N3.frac (4748235386899692106285056) (4748630915306481836989225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (24985882964496087590751099266975488630021910801871034195015947781440663482581884348476298993807468071352705698211834488565036588638548996542325513968448486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4748630915306481836989225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (24983801811705432355012377591561059881809337635509887580625322662429724596580946770293670102702032041171489683666148166943127141232212980523489191526400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4748235386899692106285056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (76147371984687114925983438367967980358530689089332595729076233028809378094256671447747359008552978700858548322416048434380687987095747 : Int) * 4748630915306481836989225 * (24983801811705432355012377591561059881809337635509887580625322662429724596580946770293670102702032041171489683666148166943127141232212980523489191526400000000000 : Int) = (76147371984687114925983438367967980358530689089332595729076233028809378094256671447747359008552978700858548322416048434380687987095747 : Int) * 24985882964496087590751099266975488630021910801871034195015947781440663482581884348476298993807468071352705698211834488565036588638548996542325513968448486328125 * (4748235386899692106285056 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G031082P06LogY) * q11EdgeS002G031082P06LogP6) / ((1 : Rat) - (q11EdgeS002G031082P06LogY ^ 2))) = N3.frac (76147371984687114925983438367967980358530689089332595729076233028809378094256671447747359008552978700858548322416048434380687987095747) (24983801811705432355012377591561059881809337635509887580625322662429724596580946770293670102702032041171489683666148166943127141232212980523489191526400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24983801811705432355012377591561059881809337635509887580625322662429724596580946770293670102702032041171489683666148166943127141232212980523489191526400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12491900905852716177506188795780529940904668817754943790312661331214862298290473385146835051351016020585744841833074083471563570616106490261744595763200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (76147371984687114925983438367967980358530689089332595729076233028809378094256671447747359008552978700858548322416048434380687987095747 : Int) * (12491900905852716177506188795780529940904668817754943790312661331214862298290473385146835051351016020585744841833074083471563570616106490261744595763200000000000 : Int) = (76147371984687114925983438367967980358530689089332595729076233028809378094256671447747359008552978700858548322416048434380687987095747 : Int) * 1 * 24983801811705432355012377591561059881809337635509887580625322662429724596580946770293670102702032041171489683666148166943127141232212980523489191526400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G031082P06LogY) * q11EdgeS002G031082P06LogP6) / ((1 : Rat) - (q11EdgeS002G031082P06LogY ^ 2)))) = N3.frac (76147371984687114925983438367967980358530689089332595729076233028809378094256671447747359008552978700858548322416048434380687987095747) (12491900905852716177506188795780529940904668817754943790312661331214862298290473385146835051351016020585744841833074083471563570616106490261744595763200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G031082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G031082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G031082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G031082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((539811865895 : Int) * 1099511627776 - (1079623731789 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G031082P06LogUp - q11EdgeS002G031082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079623731789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1079623731789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1079623731789 : Int) = (1 : Int) * 1099511627776 * (1079623731789 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G031082P06LogUp - q11EdgeS002G031082P06LogDown) / q11EdgeS002G031082P06LogDown) = N3.frac (1) (1079623731789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3646359804166470084417142222481234154440168267207580507030679281903589989098331156782042699201063184039471992096738118408964173288134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12491900905852716177506188795780529940904668817754943790312661331214862298290473385146835051351016020585744841833074083471563570616106490261744595763200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (192375273950131829133595307455020161089931899793426134370814984500708879393673290131261259790805646717020470564229340885462078987488039950030866774753280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-66558910834046954748681864714737056814157053206098602325442989900685530801838482976593562022528649344970709247550820425020304055921822888 : Int) * 12491900905852716177506188795780529940904668817754943790312661331214862298290473385146835051351016020585744841833074083471563570616106490261744595763200000000000 - (76147371984687114925983438367967980358530689089332595729076233028809378094256671447747359008552978700858548322416048434380687987095747 : Int) * 3646359804166470084417142222481234154440168267207580507030679281903589989098331156782042699201063184039471992096738118408964173288134765625) * (192375273950131829133595307455020161089931899793426134370814984500708879393673290131261259790805646717020470564229340885462078987488039950030866774753280000000000 : Int) = (-3511526397063589453372833450474169288320704030191360098348848069157363166418067691173809855047330908708761597233155220097378781580438625233074213534023593198523 : Int) * 3646359804166470084417142222481234154440168267207580507030679281903589989098331156782042699201063184039471992096738118408964173288134765625 * 12491900905852716177506188795780529940904668817754943790312661331214862298290473385146835051351016020585744841833074083471563570616106490261744595763200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082P06LogY) * q11EdgeS002G031082P06LogP6) / ((1 : Rat) - (q11EdgeS002G031082P06LogY ^ 2))))) = N3.frac (-3511526397063589453372833450474169288320704030191360098348848069157363166418067691173809855047330908708761597233155220097378781580438625233074213534023593198523) (192375273950131829133595307455020161089931899793426134370814984500708879393673290131261259790805646717020470564229340885462078987488039950030866774753280000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G031082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (192375273950131829133595307455020161089931899793426134370814984500708879393673290131261259790805646717020470564229340885462078987488039950030866774753280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (9393323923346280719413833371827156303219331044600885467324950415073675751644203619690491200722931968604515164269010785422953075560939450685100916736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3511526397063589453372833450474169288320704030191360098348848069157363166418067691173809855047330908708761597233155220097378781580438625233074213534023593198523 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 192375273950131829133595307455020161089931899793426134370814984500708879393673290131261259790805646717020470564229340885462078987488039950030866774753280000000000) * (9393323923346280719413833371827156303219331044600885467324950415073675751644203619690491200722931968604515164269010785422953075560939450685100916736000000000000000000000 : Int) = (6339494743697137736084341018816271077972257305426740677361878316994771469578914840457103906589574790004791216763097603434067535146200396754260088171328054171963242843537 : Int) * 192375273950131829133595307455020161089931899793426134370814984500708879393673290131261259790805646717020470564229340885462078987488039950030866774753280000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082P06LogY) * q11EdgeS002G031082P06LogP6) / ((1 : Rat) - (q11EdgeS002G031082P06LogY ^ 2))))) + ((q11EdgeS002G031082P06LogK : Rat) * L2.lo)) = N3.frac (6339494743697137736084341018816271077972257305426740677361878316994771469578914840457103906589574790004791216763097603434067535146200396754260088171328054171963242843537) (9393323923346280719413833371827156303219331044600885467324950415073675751644203619690491200722931968604515164269010785422953075560939450685100916736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3646359804166470084417142222481234154440168267207580507030679281903589989098331156782042699201063184039471992096738118408964173288134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12491900905852716177506188795780529940904668817754943790312661331214862298290473385146835051351016020585744841833074083471563570616106490261744595763200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (320625456583553048555992179091700268483219832989043557284691640834514798989455483552102099651342744528367450940382234809103464979146733250051444624588800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-66558910834046954748681864714737056814157053206098602325442989900685530801838482976593562022528649344970709247550820425020304055921822888 : Int) * 12491900905852716177506188795780529940904668817754943790312661331214862298290473385146835051351016020585744841833074083471563570616106490261744595763200000000000 + (76147371984687114925983438367967980358530689089332595729076233028809378094256671447747359008552978700858548322416048434380687987095747 : Int) * 3646359804166470084417142222481234154440168267207580507030679281903589989098331156782042699201063184039471992096738118408964173288134765625) * (320625456583553048555992179091700268483219832989043557284691640834514798989455483552102099651342744528367450940382234809103464979146733250051444624588800000000000 : Int) = (-5852543995105982422288051841891853599929273849835763941558421710686898691623532059376387612864142676005468344357496261109391325228583824697970724348055984415859 : Int) * 3646359804166470084417142222481234154440168267207580507030679281903589989098331156782042699201063184039471992096738118408964173288134765625 * 12491900905852716177506188795780529940904668817754943790312661331214862298290473385146835051351016020585744841833074083471563570616106490261744595763200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082P06LogY) * q11EdgeS002G031082P06LogP6) / ((1 : Rat) - (q11EdgeS002G031082P06LogY ^ 2))))) = N3.frac (-5852543995105982422288051841891853599929273849835763941558421710686898691623532059376387612864142676005468344357496261109391325228583824697970724348055984415859) (320625456583553048555992179091700268483219832989043557284691640834514798989455483552102099651342744528367450940382234809103464979146733250051444624588800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (320625456583553048555992179091700268483219832989043557284691640834514798989455483552102099651342744528367450940382234809103464979146733250051444624588800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1079623731789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (961876369750659145667976537275100805449659498967130671854074922503544396968366450656306298954028233585102352821146704427310394937440199750154333873766400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5852543995105982422288051841891853599929273849835763941558421710686898691623532059376387612864142676005468344357496261109391325228583824697970724348055984415859 : Int) * 1079623731789 + (1 : Int) * 320625456583553048555992179091700268483219832989043557284691640834514798989455483552102099651342744528367450940382234809103464979146733250051444624588800000000000) * (961876369750659145667976537275100805449659498967130671854074922503544396968366450656306298954028233585102352821146704427310394937440199750154333873766400000000000 : Int) = (-17557631984427010599367255056920560760401501525782421515902654428644725054955748398393250797543867843517538873918474269313541545500900889773444796506567953247577 : Int) * 320625456583553048555992179091700268483219832989043557284691640834514798989455483552102099651342744528367450940382234809103464979146733250051444624588800000000000 * 1079623731789 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082P06LogY) * q11EdgeS002G031082P06LogP6) / ((1 : Rat) - (q11EdgeS002G031082P06LogY ^ 2))))) + ((q11EdgeS002G031082P06LogUp - q11EdgeS002G031082P06LogDown) / q11EdgeS002G031082P06LogDown)) = N3.frac (-17557631984427010599367255056920560760401501525782421515902654428644725054955748398393250797543867843517538873918474269313541545500900889773444796506567953247577) (961876369750659145667976537275100805449659498967130671854074922503544396968366450656306298954028233585102352821146704427310394937440199750154333873766400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G031082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (961876369750659145667976537275100805449659498967130671854074922503544396968366450656306298954028233585102352821146704427310394937440199750154333873766400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (9393323923346280719413833371827156303219331044600885467324950415073675751644203619690491200722931968604515164269010785422953075560939450685100916736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-17557631984427010599367255056920560760401501525782421515902654428644725054955748398393250797543867843517538873918474269313541545500900889773444796506567953247577 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 961876369750659145667976537275100805449659498967130671854074922503544396968366450656306298954028233585102352821146704427310394937440199750154333873766400000000000) * (9393323923346280719413833371827156303219331044600885467324950415073675751644203619690491200722931968604515164269010785422953075560939450685100916736000000000000000000000 : Int) = (6339494743705838289487258875898311554797159601935036378351050635511463085291694771902214676849937613741925742263110592347724319474544527035697946238720536715861605479023 : Int) * 961876369750659145667976537275100805449659498967130671854074922503544396968366450656306298954028233585102352821146704427310394937440199750154333873766400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082P06LogY) * q11EdgeS002G031082P06LogP6) / ((1 : Rat) - (q11EdgeS002G031082P06LogY ^ 2))))) + ((q11EdgeS002G031082P06LogUp - q11EdgeS002G031082P06LogDown) / q11EdgeS002G031082P06LogDown)) + ((q11EdgeS002G031082P06LogK : Rat) * L2.hi)) = N3.frac (6339494743705838289487258875898311554797159601935036378351050635511463085291694771902214676849937613741925742263110592347724319474544527035697946238720536715861605479023) (9393323923346280719413833371827156303219331044600885467324950415073675751644203619690491200722931968604515164269010785422953075560939450685100916736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (9393323923346280719413833371827156303219331044600885467324950415073675751644203619690491200722931968604515164269010785422953075560939450685100916736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (742053424517 : Int) * 9393323923346280719413833371827156303219331044600885467324950415073675751644203619690491200722931968604515164269010785422953075560939450685100916736000000000000000000000 ≤ (6339494743697137736084341018816271077972257305426740677361878316994771469578914840457103906589574790004791216763097603434067535146200396754260088171328054171963242843537 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3266214677923827556206133394020213858885315965414298985118834631391032174097569118765136714064558307944853376645929086322308274209559554041313997798012960536949751283712 rfl
  have hInt115 : (6339494743697137736084341018816271077972257305426740677361878316994771469578914840457103906589574790004791216763097603434067535146200396754260088171328054171963242843537 : Int) * 1099511627776 < ((742053424517 : Int)+1) * 9393323923346280719413833371827156303219331044600885467324950415073675751644203619690491200722931968604515164269010785422953075560939450685100916736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6127109245422453163207699977806942444334015079186586482206115783682643577546634500925354486658373660659661787623081699100644801351379896643786918937987039463050248716287 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082P06LogY) * q11EdgeS002G031082P06LogP6) / ((1 : Rat) - (q11EdgeS002G031082P06LogY ^ 2))))) + ((q11EdgeS002G031082P06LogK : Rat) * L2.lo))) = N3.frac (742053424517) 1099511627776 := root129_rdn_cert (742053424517 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9393323923346280719413833371827156303219331044600885467324950415073675751644203619690491200722931968604515164269010785422953075560939450685100916736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((742053424519 : Int)-1) * 9393323923346280719413833371827156303219331044600885467324950415073675751644203619690491200722931968604515164269010785422953075560939450685100916736000000000000000000000 < (6339494743705838289487258875898311554797159601935036378351050635511463085291694771902214676849937613741925742263110592347724319474544527035697946238720536715861605479023 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3439250389171775865084354271460585721662792202961242801041428434887477331732796504675345172914180009748999961974731154342776739087372424825775070769367038581298952142847 rfl
  have hInt119 : (6339494743705838289487258875898311554797159601935036378351050635511463085291694771902214676849937613741925742263110592347724319474544527035697946238720536715861605479023 : Int) * 1099511627776 ≤ (742053424519 : Int) * 9393323923346280719413833371827156303219331044600885467324950415073675751644203619690491200722931968604515164269010785422953075560939450685100916736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5954073534174504854329479100366570581556538841639642666283521980186198419911407115015146027808751958855515202294279631080176336473567025859325845966632961418701047857152 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082P06LogY) * q11EdgeS002G031082P06LogP6) / ((1 : Rat) - (q11EdgeS002G031082P06LogY ^ 2))))) + ((q11EdgeS002G031082P06LogUp - q11EdgeS002G031082P06LogDown) / q11EdgeS002G031082P06LogDown)) + ((q11EdgeS002G031082P06LogK : Rat) * L2.hi))) = N3.frac (742053424519) 1099511627776 := root129_rup_cert (742053424519 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G031082P06LogPositive.lo = N3.frac (742053424517) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G031082P06LogPositive.hi = N3.frac (742053424519) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (742053424517 : Int) * 1099511627776 = (742053424517 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082P06LogY) * q11EdgeS002G031082P06LogP6) / ((1 : Rat) - (q11EdgeS002G031082P06LogY ^ 2))))) + ((q11EdgeS002G031082P06LogK : Rat) * L2.lo))) = q11EdgeS002G031082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (742053424519 : Int) * 1099511627776 = (742053424519 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G031082P06LogY * q11EdgeS002G031082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082P06LogY) * q11EdgeS002G031082P06LogP6) / ((1 : Rat) - (q11EdgeS002G031082P06LogY ^ 2))))) + ((q11EdgeS002G031082P06LogUp - q11EdgeS002G031082P06LogDown) / q11EdgeS002G031082P06LogDown)) + ((q11EdgeS002G031082P06LogK : Rat) * L2.hi))) = q11EdgeS002G031082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G031082P06LogValue : QI := ⟨((742053424517 : Rat) / 1099511627776), ((742053424519 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G031082P06LogValue_exact : logI q11EdgeS002G031082P06LogArgument = q11EdgeS002G031082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G031082P06LogArgument q11EdgeS002G031082P06LogK q11EdgeS002G031082P06LogPositive q11EdgeS002G031082P06LogValue q11EdgeS002G031082P06LogK_exact q11EdgeS002G031082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P06LogArgument = N3.frac (127538942737044010243545128935685404161) (64944177496557835733102512254025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64944177496557835733102512254025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64944177496557835733102512254024999999 rfl
  have hInt7 : (0 : Int) * 64944177496557835733102512254025000000 < (127538942737044010243545128935685404161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127538942737044010243545128935685404160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G031082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G031082P06LogPositive.lo = N3.frac (742053424517) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G031082P06LogPositive.hi = N3.frac (742053424519) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G031082P06LogValue.lo = N3.frac (742053424517) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G031082P06LogValue.hi = N3.frac (742053424519) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (742053424517 : Int) * 1099511627776 = (742053424517 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G031082P06LogPositive.lo = q11EdgeS002G031082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (742053424519 : Int) * 1099511627776 = (742053424519 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G031082P06LogPositive.hi = q11EdgeS002G031082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G031082P06AtanMagnitude : Rat := ((3727857981668062123 : Rat) / 523515526000000000)
def q11EdgeS002G031082P06AtanReduced : Rat := ((523515526000000000 : Rat) / 3727857981668062123)
def q11EdgeS002G031082P06AtanRatio : Rat := ((-1633795877668062123 : Rat) / 15434947452672248492)
def q11EdgeS002G031082P06AtanDown : Rat := ((-58191891175 : Rat) / 549755813888)
def q11EdgeS002G031082P06AtanUp : Rat := ((-116383782349 : Rat) / 1099511627776)
def q11EdgeS002G031082P06AtanIndex : Nat := 1
theorem q11EdgeS002G031082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G031082P06AtanArgument = q11EdgeS002G031082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G031082P06AtanArgument = N3.frac (3727857981668062123) (523515526000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (523515526000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523515525999999999 rfl
  have hInt5 : (0 : Int) * 523515526000000000 ≤ (3727857981668062123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3727857981668062123 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G031082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G031082P06AtanMagnitude = N3.frac (3727857981668062123) (523515526000000000) := rfl
  have hInt8 : (523515526000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (523515526000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3727857981668062123 : Int) * 523515526000000000 = (3727857981668062123 : Int) * 523515526000000000 := rfl
  have hBridge11 : q11EdgeS002G031082P06AtanArgument = q11EdgeS002G031082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G031082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G031082P06AtanMagnitude = q11EdgeS002G031082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G031082P06AtanMagnitude = N3.frac (3727857981668062123) (523515526000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (523515526000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523515525999999999 rfl
  have hInt5 : (1 : Int) * 523515526000000000 < (3727857981668062123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3204342455668062122 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G031082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (523515526000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3727857981668062123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3727857981668062123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 523515526000000000 * (3727857981668062123 : Int) = (523515526000000000 : Int) * 1 * (3727857981668062123 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G031082P06AtanMagnitude) = N3.frac (523515526000000000) (3727857981668062123) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G031082P06AtanReduced = N3.frac (523515526000000000) (3727857981668062123) := rfl
  have hInt14 : (3727857981668062123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3727857981668062123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (523515526000000000 : Int) * 3727857981668062123 = (523515526000000000 : Int) * 3727857981668062123 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G031082P06AtanMagnitude) = q11EdgeS002G031082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G031082P06AtanIndex_exact : atIdx q11EdgeS002G031082P06AtanReduced = q11EdgeS002G031082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G031082P06AtanReduced = N3.frac (523515526000000000) (3727857981668062123) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3727857981668062123 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3727857981668062122 rfl
  have hInt12 : (1 : Int) * 3727857981668062123 ≤ (523515526000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 460266226331937877 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G031082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3727857981668062123 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3727857981668062122 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (523515526000000000 : Int) * 8 < (3 : Int) * 3727857981668062123 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6995449737004186368 rfl
  have hBridge25 : q11EdgeS002G031082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G031082P06AtanIndex]
theorem q11EdgeS002G031082P06AtanRatio_exact : (q11EdgeS002G031082P06AtanReduced - (q11EdgeS002G031082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G031082P06AtanReduced * ((q11EdgeS002G031082P06AtanIndex : Rat) / 4)) = q11EdgeS002G031082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G031082P06AtanReduced = N3.frac (523515526000000000) (3727857981668062123) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G031082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G031082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G031082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G031082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3727857981668062123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14911431926672248492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((523515526000000000 : Int) * 4 - (1 : Int) * 3727857981668062123) * (14911431926672248492 : Int) = (-1633795877668062123 : Int) * 3727857981668062123 * 4 := rfl
  have hBridge16 : (q11EdgeS002G031082P06AtanReduced - ((q11EdgeS002G031082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1633795877668062123) (14911431926672248492) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3727857981668062123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3727857981668062123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (523515526000000000 : Int) * (1 : Int) * (3727857981668062123 : Int) = (130878881500000000 : Int) * 3727857981668062123 * 4 := rfl
  have hBridge22 : (q11EdgeS002G031082P06AtanReduced * ((q11EdgeS002G031082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (130878881500000000) (3727857981668062123) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3727857981668062123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3727857981668062123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3727857981668062123 + (130878881500000000 : Int) * 1) * (3727857981668062123 : Int) = (3858736863168062123 : Int) * 1 * 3727857981668062123 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G031082P06AtanReduced * ((q11EdgeS002G031082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3858736863168062123) (3727857981668062123) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14911431926672248492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3727857981668062123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15434947452672248492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3858736863168062123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1633795877668062123 : Int) * 3727857981668062123 * (15434947452672248492 : Int) = (-1633795877668062123 : Int) * 14911431926672248492 * (3858736863168062123 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G031082P06AtanReduced - ((q11EdgeS002G031082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G031082P06AtanReduced * ((q11EdgeS002G031082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1633795877668062123) (15434947452672248492) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G031082P06AtanRatio = N3.frac (-1633795877668062123) (15434947452672248492) := rfl
  have hInt35 : (15434947452672248492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15434947452672248492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1633795877668062123 : Int) * 15434947452672248492 = (-1633795877668062123 : Int) * 15434947452672248492 := rfl
  have hBridge38 : ((q11EdgeS002G031082P06AtanReduced - ((q11EdgeS002G031082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G031082P06AtanReduced * ((q11EdgeS002G031082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G031082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G031082P06AtanDown_exact : rdn q11EdgeS002G031082P06AtanRatio = q11EdgeS002G031082P06AtanDown := by
  have hBridge1 : q11EdgeS002G031082P06AtanRatio = N3.frac (-1633795877668062123) (15434947452672248492) := rfl
  have hInt2 : 0 < (15434947452672248492 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-116383782350 : Int) * 15434947452672248492 ≤ (-1633795877668062123 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6964342510823387752 rfl
  have hInt4 : (-1633795877668062123 : Int) * 1099511627776 < ((-116383782350 : Int)+1) * 15434947452672248492 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8470604941848860739 rfl
  have hBridge5 : (rdn q11EdgeS002G031082P06AtanRatio) = N3.frac (-116383782350) 1099511627776 := root129_rdn_cert (-116383782350 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G031082P06AtanDown = N3.frac (-58191891175) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-116383782350 : Int) * 549755813888 = (-58191891175 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G031082P06AtanRatio) = q11EdgeS002G031082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G031082P06AtanUp_exact : rup q11EdgeS002G031082P06AtanRatio = q11EdgeS002G031082P06AtanUp := by
  have hBridge1 : q11EdgeS002G031082P06AtanRatio = N3.frac (-1633795877668062123) (15434947452672248492) := rfl
  have hInt2 : 0 < (15434947452672248492 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-116383782349 : Int)-1) * 15434947452672248492 < (-1633795877668062123 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6964342510823387751 rfl
  have hInt4 : (-1633795877668062123 : Int) * 1099511627776 ≤ (-116383782349 : Int) * 15434947452672248492 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8470604941848860740 rfl
  have hBridge5 : (rup q11EdgeS002G031082P06AtanRatio) = N3.frac (-116383782349) 1099511627776 := root129_rup_cert (-116383782349 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G031082P06AtanUp = N3.frac (-116383782349) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-116383782349 : Int) * 1099511627776 = (-116383782349 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G031082P06AtanRatio) = q11EdgeS002G031082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G031082P06AtanH0 : Rat := ((158279507125045541471411888883181215209501093708113566419743041796921515740474866960002778327335304225547441365399663987 : Rat) / (63 * 2 ^ 390))
def q11EdgeS002G031082P06AtanH1 : Rat := ((174049115689897946032103921315902924108585856302727077287043195165242411382778205952282030706141 : Rat) / (63 * 2 ^ 312))
def q11EdgeS002G031082P06AtanH2 : Rat := ((1725440986229866179599745966051084413285179073629505978639486648668231967 : Rat) / (315 * 2 ^ 234))
def q11EdgeS002G031082P06AtanH3 : Rat := ((814996229058430697685019320033533322486091463549 : Rat) / (63 * 2 ^ 156))
def q11EdgeS002G031082P06AtanH4 : Rat := ((299460848923047531319669 : Rat) / (9 * 2 ^ 78))
def q11EdgeS002G031082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G031082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G031082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G031082P06AtanP1 : Rat := ((3386296198523042880625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G031082P06AtanP2 : Rat := ((11467001944131611440376384582472498000390625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G031082P06AtanP3 : Rat := ((38830665091869217961150928162510107044524629191307614875244140625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G031082P06AtanP4 : Rat := ((131492133586718156421314605769045472427958493067130058086468976815060639062652587890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G031082P06AtanP5 : Rat := ((445271312100387820717791313452181281922737461330365297471494848516860300165356396708267486767673492431640625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G031082P06AtanP6 : Rat := ((1507820551476910661362822620628447353557363205941761869238695828882255667740191757767376079172450550758639436950743198394775390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G031082P06AtanH6_exact : hsum (-q11EdgeS002G031082P06AtanDown ^ 2) 6 0 = q11EdgeS002G031082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G031082P06AtanDown = N3.frac (-58191891175) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-58191891175 : Int) * (-58191891175 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3386296198523042880625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G031082P06AtanDown * q11EdgeS002G031082P06AtanDown) = N3.frac (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P06AtanDown ^ 2) = (q11EdgeS002G031082P06AtanDown * q11EdgeS002G031082P06AtanDown) := pow_two q11EdgeS002G031082P06AtanDown
  have hBridge8 : (q11EdgeS002G031082P06AtanDown ^ 2) = N3.frac (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P06AtanDown ^ 2)) = N3.frac (-3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G031082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G031082P06AtanH5_exact : hsum (-q11EdgeS002G031082P06AtanDown ^ 2) 5 1 = q11EdgeS002G031082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G031082P06AtanDown = N3.frac (-58191891175) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-58191891175 : Int) * (-58191891175 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3386296198523042880625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G031082P06AtanDown * q11EdgeS002G031082P06AtanDown) = N3.frac (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P06AtanDown ^ 2) = (q11EdgeS002G031082P06AtanDown * q11EdgeS002G031082P06AtanDown) := pow_two q11EdgeS002G031082P06AtanDown
  have hBridge8 : (q11EdgeS002G031082P06AtanDown ^ 2) = N3.frac (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P06AtanDown ^ 2)) = N3.frac (-3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3386296198523042880625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P06AtanDown ^ 2)) * q11EdgeS002G031082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G031082P06AtanDown ^ 2)) * q11EdgeS002G031082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G031082P06AtanDown ^ 2)) * q11EdgeS002G031082P06AtanH6)) = q11EdgeS002G031082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P06AtanDown ^ 2) 5 0 q11EdgeS002G031082P06AtanH6 q11EdgeS002G031082P06AtanH5 q11EdgeS002G031082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c27ed764396026e1 : q11EdgeS002G031082P06AtanH4 = N3.frac (299460848923047531319669) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G031082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P06AtanH4_exact : hsum (-q11EdgeS002G031082P06AtanDown ^ 2) 4 2 = q11EdgeS002G031082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G031082P06AtanDown = N3.frac (-58191891175) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-58191891175 : Int) * (-58191891175 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3386296198523042880625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G031082P06AtanDown * q11EdgeS002G031082P06AtanDown) = N3.frac (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P06AtanDown ^ 2) = (q11EdgeS002G031082P06AtanDown * q11EdgeS002G031082P06AtanDown) := pow_two q11EdgeS002G031082P06AtanDown
  have hBridge8 : (q11EdgeS002G031082P06AtanDown ^ 2) = N3.frac (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P06AtanDown ^ 2)) = N3.frac (-3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P06AtanH4 = N3.frac (299460848923047531319669) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c27ed764396026e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-3386296198523042880625 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-307845108956640261875 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P06AtanDown ^ 2)) * q11EdgeS002G031082P06AtanH5) = N3.frac (-307845108956640261875) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-307845108956640261875 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (299460848923047531319669 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G031082P06AtanDown ^ 2)) * q11EdgeS002G031082P06AtanH5)) = N3.frac (299460848923047531319669) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (299460848923047531319669 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (299460848923047531319669 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G031082P06AtanDown ^ 2)) * q11EdgeS002G031082P06AtanH5)) = q11EdgeS002G031082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P06AtanDown ^ 2) 4 1 q11EdgeS002G031082P06AtanH5 q11EdgeS002G031082P06AtanH4 q11EdgeS002G031082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_501dd49128b1fe5b : q11EdgeS002G031082P06AtanH3 = N3.frac (814996229058430697685019320033533322486091463549) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G031082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P06AtanH3_exact : hsum (-q11EdgeS002G031082P06AtanDown ^ 2) 3 3 = q11EdgeS002G031082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G031082P06AtanDown = N3.frac (-58191891175) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-58191891175 : Int) * (-58191891175 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3386296198523042880625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G031082P06AtanDown * q11EdgeS002G031082P06AtanDown) = N3.frac (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P06AtanDown ^ 2) = (q11EdgeS002G031082P06AtanDown * q11EdgeS002G031082P06AtanDown) := pow_two q11EdgeS002G031082P06AtanDown
  have hBridge8 : (q11EdgeS002G031082P06AtanDown ^ 2) = N3.frac (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P06AtanDown ^ 2)) = N3.frac (-3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P06AtanH3 = N3.frac (814996229058430697685019320033533322486091463549) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_501dd49128b1fe5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P06AtanH4 = N3.frac (299460848923047531319669) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c27ed764396026e1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-3386296198523042880625 : Int) * (299460848923047531319669 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-1014063134314599114936199767053696581481513125 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P06AtanDown ^ 2)) * q11EdgeS002G031082P06AtanH4) = N3.frac (-1014063134314599114936199767053696581481513125) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-1014063134314599114936199767053696581481513125 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (814996229058430697685019320033533322486091463549 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G031082P06AtanDown ^ 2)) * q11EdgeS002G031082P06AtanH4)) = N3.frac (814996229058430697685019320033533322486091463549) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (814996229058430697685019320033533322486091463549 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (814996229058430697685019320033533322486091463549 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G031082P06AtanDown ^ 2)) * q11EdgeS002G031082P06AtanH4)) = q11EdgeS002G031082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P06AtanDown ^ 2) 3 2 q11EdgeS002G031082P06AtanH4 q11EdgeS002G031082P06AtanH3 q11EdgeS002G031082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_602a0f9b1762832a : q11EdgeS002G031082P06AtanH2 = N3.frac (1725440986229866179599745966051084413285179073629505978639486648668231967) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G031082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P06AtanH2_exact : hsum (-q11EdgeS002G031082P06AtanDown ^ 2) 2 4 = q11EdgeS002G031082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G031082P06AtanDown = N3.frac (-58191891175) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-58191891175 : Int) * (-58191891175 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3386296198523042880625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G031082P06AtanDown * q11EdgeS002G031082P06AtanDown) = N3.frac (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P06AtanDown ^ 2) = (q11EdgeS002G031082P06AtanDown * q11EdgeS002G031082P06AtanDown) := pow_two q11EdgeS002G031082P06AtanDown
  have hBridge8 : (q11EdgeS002G031082P06AtanDown ^ 2) = N3.frac (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P06AtanDown ^ 2)) = N3.frac (-3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P06AtanH2 = N3.frac (1725440986229866179599745966051084413285179073629505978639486648668231967) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_602a0f9b1762832a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P06AtanH3 = N3.frac (814996229058430697685019320033533322486091463549) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_501dd49128b1fe5b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-3386296198523042880625 : Int) * (814996229058430697685019320033533322486091463549 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-2759818632271178966762502248545200146500077471486286652293891145838125 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P06AtanDown ^ 2)) * q11EdgeS002G031082P06AtanH3) = N3.frac (-2759818632271178966762502248545200146500077471486286652293891145838125) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-2759818632271178966762502248545200146500077471486286652293891145838125 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1725440986229866179599745966051084413285179073629505978639486648668231967 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G031082P06AtanDown ^ 2)) * q11EdgeS002G031082P06AtanH3)) = N3.frac (1725440986229866179599745966051084413285179073629505978639486648668231967) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1725440986229866179599745966051084413285179073629505978639486648668231967 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1725440986229866179599745966051084413285179073629505978639486648668231967 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G031082P06AtanDown ^ 2)) * q11EdgeS002G031082P06AtanH3)) = q11EdgeS002G031082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P06AtanDown ^ 2) 2 3 q11EdgeS002G031082P06AtanH3 q11EdgeS002G031082P06AtanH2 q11EdgeS002G031082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_24ba933dcf53b326 : q11EdgeS002G031082P06AtanH1 = N3.frac (174049115689897946032103921315902924108585856302727077287043195165242411382778205952282030706141) (((63 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G031082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P06AtanH1_exact : hsum (-q11EdgeS002G031082P06AtanDown ^ 2) 1 5 = q11EdgeS002G031082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G031082P06AtanDown = N3.frac (-58191891175) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-58191891175 : Int) * (-58191891175 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3386296198523042880625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G031082P06AtanDown * q11EdgeS002G031082P06AtanDown) = N3.frac (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P06AtanDown ^ 2) = (q11EdgeS002G031082P06AtanDown * q11EdgeS002G031082P06AtanDown) := pow_two q11EdgeS002G031082P06AtanDown
  have hBridge8 : (q11EdgeS002G031082P06AtanDown ^ 2) = N3.frac (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P06AtanDown ^ 2)) = N3.frac (-3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P06AtanH1 = N3.frac (174049115689897946032103921315902924108585856302727077287043195165242411382778205952282030706141) (((63 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_24ba933dcf53b326
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P06AtanH2 = N3.frac (1725440986229866179599745966051084413285179073629505978639486648668231967) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_602a0f9b1762832a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-3386296198523042880625 : Int) * (1725440986229866179599745966051084413285179073629505978639486648668231967 : Int) * (((63 * 2 ^ 312 : Nat) : Int) : Int) = (-1168570850489209164362703018318147792417249046842095247675061726424050497664964166789077987875 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P06AtanDown ^ 2)) * q11EdgeS002G031082P06AtanH2) = N3.frac (-1168570850489209164362703018318147792417249046842095247675061726424050497664964166789077987875) (((63 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 312 : Nat) : Int) + (-1168570850489209164362703018318147792417249046842095247675061726424050497664964166789077987875 : Int) * 3) * (((63 * 2 ^ 312 : Nat) : Int) : Int) = (174049115689897946032103921315902924108585856302727077287043195165242411382778205952282030706141 : Int) * 3 * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G031082P06AtanDown ^ 2)) * q11EdgeS002G031082P06AtanH2)) = N3.frac (174049115689897946032103921315902924108585856302727077287043195165242411382778205952282030706141) (((63 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (174049115689897946032103921315902924108585856302727077287043195165242411382778205952282030706141 : Int) * ((63 * 2 ^ 312 : Nat) : Int) = (174049115689897946032103921315902924108585856302727077287043195165242411382778205952282030706141 : Int) * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G031082P06AtanDown ^ 2)) * q11EdgeS002G031082P06AtanH2)) = q11EdgeS002G031082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P06AtanDown ^ 2) 1 4 q11EdgeS002G031082P06AtanH2 q11EdgeS002G031082P06AtanH1 q11EdgeS002G031082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c3d394fd90bce5fb : q11EdgeS002G031082P06AtanH0 = N3.frac (158279507125045541471411888883181215209501093708113566419743041796921515740474866960002778327335304225547441365399663987) (((63 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G031082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P06AtanH0_exact : hsum (-q11EdgeS002G031082P06AtanDown ^ 2) 0 6 = q11EdgeS002G031082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G031082P06AtanDown = N3.frac (-58191891175) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-58191891175 : Int) * (-58191891175 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3386296198523042880625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G031082P06AtanDown * q11EdgeS002G031082P06AtanDown) = N3.frac (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P06AtanDown ^ 2) = (q11EdgeS002G031082P06AtanDown * q11EdgeS002G031082P06AtanDown) := pow_two q11EdgeS002G031082P06AtanDown
  have hBridge8 : (q11EdgeS002G031082P06AtanDown ^ 2) = N3.frac (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P06AtanDown ^ 2)) = N3.frac (-3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P06AtanH0 = N3.frac (158279507125045541471411888883181215209501093708113566419743041796921515740474866960002778327335304225547441365399663987) (((63 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c3d394fd90bce5fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P06AtanH1 = N3.frac (174049115689897946032103921315902924108585856302727077287043195165242411382778205952282030706141) (((63 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_24ba933dcf53b326
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-3386296198523042880625 : Int) * (174049115689897946032103921315902924108585856302727077287043195165242411382778205952282030706141 : Int) * (((63 * 2 ^ 390 : Nat) : Int) : Int) = (-589381858816998712497200800597835652580415030403114545424477208997234442201886225219543212360675638184882691517418125 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P06AtanDown ^ 2)) * q11EdgeS002G031082P06AtanH1) = N3.frac (-589381858816998712497200800597835652580415030403114545424477208997234442201886225219543212360675638184882691517418125) (((63 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 390 : Nat) : Int) + (-589381858816998712497200800597835652580415030403114545424477208997234442201886225219543212360675638184882691517418125 : Int) * 1) * (((63 * 2 ^ 390 : Nat) : Int) : Int) = (158279507125045541471411888883181215209501093708113566419743041796921515740474866960002778327335304225547441365399663987 : Int) * 1 * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G031082P06AtanDown ^ 2)) * q11EdgeS002G031082P06AtanH1)) = N3.frac (158279507125045541471411888883181215209501093708113566419743041796921515740474866960002778327335304225547441365399663987) (((63 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (158279507125045541471411888883181215209501093708113566419743041796921515740474866960002778327335304225547441365399663987 : Int) * ((63 * 2 ^ 390 : Nat) : Int) = (158279507125045541471411888883181215209501093708113566419743041796921515740474866960002778327335304225547441365399663987 : Int) * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G031082P06AtanDown ^ 2)) * q11EdgeS002G031082P06AtanH1)) = q11EdgeS002G031082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P06AtanDown ^ 2) 0 5 q11EdgeS002G031082P06AtanH1 q11EdgeS002G031082P06AtanH0 q11EdgeS002G031082P06AtanH1_exact hBridge33
theorem q11EdgeS002G031082P06AtanP0_exact : (q11EdgeS002G031082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G031082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G031082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G031082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8aa8ef3bb6ed4c55 : q11EdgeS002G031082P06AtanP1 = N3.frac (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G031082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P06AtanP1_exact : (q11EdgeS002G031082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G031082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G031082P06AtanP1 = N3.frac (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8aa8ef3bb6ed4c55
  have hBridge2 : q11EdgeS002G031082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G031082P06AtanDown = N3.frac (-58191891175) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-58191891175 : Int) * (-58191891175 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3386296198523042880625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G031082P06AtanDown * q11EdgeS002G031082P06AtanDown) = N3.frac (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P06AtanDown ^ 2) = (q11EdgeS002G031082P06AtanDown * q11EdgeS002G031082P06AtanDown) := pow_two q11EdgeS002G031082P06AtanDown
  have hBridge10 : (q11EdgeS002G031082P06AtanDown ^ 2) = N3.frac (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3386296198523042880625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3386296198523042880625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P06AtanP0 * (q11EdgeS002G031082P06AtanDown ^ 2)) = N3.frac (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3386296198523042880625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3386296198523042880625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P06AtanP0 * (q11EdgeS002G031082P06AtanDown ^ 2)) = q11EdgeS002G031082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P06AtanDown ^ 2) 0 q11EdgeS002G031082P06AtanP0 q11EdgeS002G031082P06AtanP1 q11EdgeS002G031082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_63588510eecdfdde : q11EdgeS002G031082P06AtanP2 = N3.frac (11467001944131611440376384582472498000390625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G031082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P06AtanP2_exact : (q11EdgeS002G031082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G031082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G031082P06AtanP2 = N3.frac (11467001944131611440376384582472498000390625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_63588510eecdfdde
  have hBridge2 : q11EdgeS002G031082P06AtanP1 = N3.frac (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8aa8ef3bb6ed4c55
  have hBridge3 : q11EdgeS002G031082P06AtanDown = N3.frac (-58191891175) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-58191891175 : Int) * (-58191891175 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3386296198523042880625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G031082P06AtanDown * q11EdgeS002G031082P06AtanDown) = N3.frac (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P06AtanDown ^ 2) = (q11EdgeS002G031082P06AtanDown * q11EdgeS002G031082P06AtanDown) := pow_two q11EdgeS002G031082P06AtanDown
  have hBridge10 : (q11EdgeS002G031082P06AtanDown ^ 2) = N3.frac (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3386296198523042880625 : Int) * (3386296198523042880625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (11467001944131611440376384582472498000390625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P06AtanP1 * (q11EdgeS002G031082P06AtanDown ^ 2)) = N3.frac (11467001944131611440376384582472498000390625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11467001944131611440376384582472498000390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (11467001944131611440376384582472498000390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P06AtanP1 * (q11EdgeS002G031082P06AtanDown ^ 2)) = q11EdgeS002G031082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P06AtanDown ^ 2) 1 q11EdgeS002G031082P06AtanP1 q11EdgeS002G031082P06AtanP2 q11EdgeS002G031082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_54b4472843440524 : q11EdgeS002G031082P06AtanP3 = N3.frac (38830665091869217961150928162510107044524629191307614875244140625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G031082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P06AtanP3_exact : (q11EdgeS002G031082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G031082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G031082P06AtanP3 = N3.frac (38830665091869217961150928162510107044524629191307614875244140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_54b4472843440524
  have hBridge2 : q11EdgeS002G031082P06AtanP2 = N3.frac (11467001944131611440376384582472498000390625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_63588510eecdfdde
  have hBridge3 : q11EdgeS002G031082P06AtanDown = N3.frac (-58191891175) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-58191891175 : Int) * (-58191891175 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3386296198523042880625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G031082P06AtanDown * q11EdgeS002G031082P06AtanDown) = N3.frac (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P06AtanDown ^ 2) = (q11EdgeS002G031082P06AtanDown * q11EdgeS002G031082P06AtanDown) := pow_two q11EdgeS002G031082P06AtanDown
  have hBridge10 : (q11EdgeS002G031082P06AtanDown ^ 2) = N3.frac (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11467001944131611440376384582472498000390625 : Int) * (3386296198523042880625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (38830665091869217961150928162510107044524629191307614875244140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P06AtanP2 * (q11EdgeS002G031082P06AtanDown ^ 2)) = N3.frac (38830665091869217961150928162510107044524629191307614875244140625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38830665091869217961150928162510107044524629191307614875244140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (38830665091869217961150928162510107044524629191307614875244140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P06AtanP2 * (q11EdgeS002G031082P06AtanDown ^ 2)) = q11EdgeS002G031082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P06AtanDown ^ 2) 2 q11EdgeS002G031082P06AtanP2 q11EdgeS002G031082P06AtanP3 q11EdgeS002G031082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_89fb370310c8f68e : q11EdgeS002G031082P06AtanP4 = N3.frac (131492133586718156421314605769045472427958493067130058086468976815060639062652587890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G031082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P06AtanP4_exact : (q11EdgeS002G031082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G031082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G031082P06AtanP4 = N3.frac (131492133586718156421314605769045472427958493067130058086468976815060639062652587890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_89fb370310c8f68e
  have hBridge2 : q11EdgeS002G031082P06AtanP3 = N3.frac (38830665091869217961150928162510107044524629191307614875244140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_54b4472843440524
  have hBridge3 : q11EdgeS002G031082P06AtanDown = N3.frac (-58191891175) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-58191891175 : Int) * (-58191891175 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3386296198523042880625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G031082P06AtanDown * q11EdgeS002G031082P06AtanDown) = N3.frac (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P06AtanDown ^ 2) = (q11EdgeS002G031082P06AtanDown * q11EdgeS002G031082P06AtanDown) := pow_two q11EdgeS002G031082P06AtanDown
  have hBridge10 : (q11EdgeS002G031082P06AtanDown ^ 2) = N3.frac (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38830665091869217961150928162510107044524629191307614875244140625 : Int) * (3386296198523042880625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (131492133586718156421314605769045472427958493067130058086468976815060639062652587890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P06AtanP3 * (q11EdgeS002G031082P06AtanDown ^ 2)) = N3.frac (131492133586718156421314605769045472427958493067130058086468976815060639062652587890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (131492133586718156421314605769045472427958493067130058086468976815060639062652587890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (131492133586718156421314605769045472427958493067130058086468976815060639062652587890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P06AtanP3 * (q11EdgeS002G031082P06AtanDown ^ 2)) = q11EdgeS002G031082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P06AtanDown ^ 2) 3 q11EdgeS002G031082P06AtanP3 q11EdgeS002G031082P06AtanP4 q11EdgeS002G031082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_492a5dc881fd6168 : q11EdgeS002G031082P06AtanP5 = N3.frac (445271312100387820717791313452181281922737461330365297471494848516860300165356396708267486767673492431640625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G031082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P06AtanP5_exact : (q11EdgeS002G031082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G031082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G031082P06AtanP5 = N3.frac (445271312100387820717791313452181281922737461330365297471494848516860300165356396708267486767673492431640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_492a5dc881fd6168
  have hBridge2 : q11EdgeS002G031082P06AtanP4 = N3.frac (131492133586718156421314605769045472427958493067130058086468976815060639062652587890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_89fb370310c8f68e
  have hBridge3 : q11EdgeS002G031082P06AtanDown = N3.frac (-58191891175) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-58191891175 : Int) * (-58191891175 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3386296198523042880625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G031082P06AtanDown * q11EdgeS002G031082P06AtanDown) = N3.frac (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P06AtanDown ^ 2) = (q11EdgeS002G031082P06AtanDown * q11EdgeS002G031082P06AtanDown) := pow_two q11EdgeS002G031082P06AtanDown
  have hBridge10 : (q11EdgeS002G031082P06AtanDown ^ 2) = N3.frac (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (131492133586718156421314605769045472427958493067130058086468976815060639062652587890625 : Int) * (3386296198523042880625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (445271312100387820717791313452181281922737461330365297471494848516860300165356396708267486767673492431640625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P06AtanP4 * (q11EdgeS002G031082P06AtanDown ^ 2)) = N3.frac (445271312100387820717791313452181281922737461330365297471494848516860300165356396708267486767673492431640625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (445271312100387820717791313452181281922737461330365297471494848516860300165356396708267486767673492431640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (445271312100387820717791313452181281922737461330365297471494848516860300165356396708267486767673492431640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P06AtanP4 * (q11EdgeS002G031082P06AtanDown ^ 2)) = q11EdgeS002G031082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P06AtanDown ^ 2) 4 q11EdgeS002G031082P06AtanP4 q11EdgeS002G031082P06AtanP5 q11EdgeS002G031082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5a19bc01540a4ceb : q11EdgeS002G031082P06AtanP6 = N3.frac (1507820551476910661362822620628447353557363205941761869238695828882255667740191757767376079172450550758639436950743198394775390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G031082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P06AtanP6_exact : (q11EdgeS002G031082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G031082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G031082P06AtanP6 = N3.frac (1507820551476910661362822620628447353557363205941761869238695828882255667740191757767376079172450550758639436950743198394775390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5a19bc01540a4ceb
  have hBridge2 : q11EdgeS002G031082P06AtanP5 = N3.frac (445271312100387820717791313452181281922737461330365297471494848516860300165356396708267486767673492431640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_492a5dc881fd6168
  have hBridge3 : q11EdgeS002G031082P06AtanDown = N3.frac (-58191891175) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-58191891175 : Int) * (-58191891175 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3386296198523042880625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G031082P06AtanDown * q11EdgeS002G031082P06AtanDown) = N3.frac (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P06AtanDown ^ 2) = (q11EdgeS002G031082P06AtanDown * q11EdgeS002G031082P06AtanDown) := pow_two q11EdgeS002G031082P06AtanDown
  have hBridge10 : (q11EdgeS002G031082P06AtanDown ^ 2) = N3.frac (3386296198523042880625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (445271312100387820717791313452181281922737461330365297471494848516860300165356396708267486767673492431640625 : Int) * (3386296198523042880625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1507820551476910661362822620628447353557363205941761869238695828882255667740191757767376079172450550758639436950743198394775390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P06AtanP5 * (q11EdgeS002G031082P06AtanDown ^ 2)) = N3.frac (1507820551476910661362822620628447353557363205941761869238695828882255667740191757767376079172450550758639436950743198394775390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1507820551476910661362822620628447353557363205941761869238695828882255667740191757767376079172450550758639436950743198394775390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1507820551476910661362822620628447353557363205941761869238695828882255667740191757767376079172450550758639436950743198394775390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P06AtanP5 * (q11EdgeS002G031082P06AtanDown ^ 2)) = q11EdgeS002G031082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P06AtanDown ^ 2) 5 q11EdgeS002G031082P06AtanP5 q11EdgeS002G031082P06AtanP6 q11EdgeS002G031082P06AtanP5_exact hBridge19
def q11EdgeS002G031082P06AtanSeries : QI := ⟨((-36188466062614307096710841034852138557650016829043715963495569506800643280797382425376618878748034788290137830200777334789340839930651152395729451375400825 : Rat) / (819 * 2 ^ 507)), ((-36188466062291152847133643929030931245404382891961181809184600671106570008482126282189945907355443626564180776879262025353817042680904252493947272949393543 : Rat) / (819 * 2 ^ 507))⟩
def q11EdgeS002G031082P06AtanShifted : QI := ⟨((22829748482827386664550019961773895572768622045988928601178268188350843171542259232628489608782417589063802382859037957256424940364117574451228171379344994781877233503027 : Rat) / (390529632568359375 * 2 ^ 507)), ((22829748482981478618906933182291599583388777066549286602391970806776043828594051827818147186145422677679698128116860794437710466158465172827434905704011874936073530389709 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS002G031082P06AtanPositive : QI := ⟨((234198982190630214939919511995547072923374282392034770547463568152215179917241149395199940834316750523299936393343689347721260763641473741047562563874012629497130923313971 : Rat) / (390529632568359375 * 2 ^ 507)), ((234198982190784306895094573076131592177994926414579321574087863371870016213510109846368215836989639785636961962092392160704113731544119587152208303664707383464399749526733 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS002G031082P06AtanValue : QI := ⟨((1573703951941 : Rat) / 1099511627776), ((1573703951943 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4fcf8f4e5e09599e : q11EdgeS002G031082P06AtanSeries.lo = N3.frac (-36188466062614307096710841034852138557650016829043715963495569506800643280797382425376618878748034788290137830200777334789340839930651152395729451375400825) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G031082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_57ec8f3d4b5bdd0a : q11EdgeS002G031082P06AtanSeries.hi = N3.frac (-36188466062291152847133643929030931245404382891961181809184600671106570008482126282189945907355443626564180776879262025353817042680904252493947272949393543) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G031082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P06AtanSeries_exact : atser q11EdgeS002G031082P06AtanRatio = q11EdgeS002G031082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G031082P06AtanRatio q11EdgeS002G031082P06AtanDown q11EdgeS002G031082P06AtanUp q11EdgeS002G031082P06AtanH0 q11EdgeS002G031082P06AtanP6 q11EdgeS002G031082P06AtanSeries
    q11EdgeS002G031082P06AtanDown_exact q11EdgeS002G031082P06AtanUp_exact q11EdgeS002G031082P06AtanH0_exact q11EdgeS002G031082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P06AtanDown = N3.frac (-58191891175) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G031082P06AtanUp = N3.frac (-116383782349) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G031082P06AtanH0 = N3.frac (158279507125045541471411888883181215209501093708113566419743041796921515740474866960002778327335304225547441365399663987) (((63 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c3d394fd90bce5fb
  have hBridge7 : q11EdgeS002G031082P06AtanP6 = N3.frac (1507820551476910661362822620628447353557363205941761869238695828882255667740191757767376079172450550758639436950743198394775390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5a19bc01540a4ceb
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-58191891175 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58191891174 rfl
  have hBridge11 : q11EdgeS002G031082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (-58191891175 : Int) * (158279507125045541471411888883181215209501093708113566419743041796921515740474866960002778327335304225547441365399663987 : Int) * (((63 * 2 ^ 429 : Nat) : Int) : Int) = (-9210583853853287266223350011491273563275542471106021871638821459709933293985763000959084754121944551228574362735030657113070614725 : Int) * 549755813888 * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G031082P06AtanDown * q11EdgeS002G031082P06AtanH0) = N3.frac (-9210583853853287266223350011491273563275542471106021871638821459709933293985763000959084754121944551228574362735030657113070614725) (((63 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G031082P06AtanDown) = N3.frac (58191891175) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-58191891175) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (58191891175 : Int) * (1507820551476910661362822620628447353557363205941761869238695828882255667740191757767376079172450550758639436950743198394775390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (87742929442972870731222651130438918507426828800112120082502767773242643705664196941631109764501426507815559806100922036360204219818115234375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G031082P06AtanDown) * q11EdgeS002G031082P06AtanP6) = N3.frac (87742929442972870731222651130438918507426828800112120082502767773242643705664196941631109764501426507815559806100922036360204219818115234375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (87742929442972870731222651130438918507426828800112120082502767773242643705664196941631109764501426507815559806100922036360204219818115234375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (87742929442972870731222651130438918507426828800112120082502767773242643705664196941631109764501426507815559806100922036360204219818115234375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G031082P06AtanDown) * q11EdgeS002G031082P06AtanP6) / (13 : Rat)) = N3.frac (87742929442972870731222651130438918507426828800112120082502767773242643705664196941631109764501426507815559806100922036360204219818115234375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt33 : ((-9210583853853287266223350011491273563275542471106021871638821459709933293985763000959084754121944551228574362735030657113070614725 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (87742929442972870731222651130438918507426828800112120082502767773242643705664196941631109764501426507815559806100922036360204219818115234375 : Int) * ((63 * 2 ^ 429 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (-36188466062614307096710841034852138557650016829043715963495569506800643280797382425376618878748034788290137830200777334789340839930651152395729451375400825 : Int) * ((63 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G031082P06AtanDown * q11EdgeS002G031082P06AtanH0) - (((-q11EdgeS002G031082P06AtanDown) * q11EdgeS002G031082P06AtanP6) / (13 : Rat))) = N3.frac (-36188466062614307096710841034852138557650016829043715963495569506800643280797382425376618878748034788290137830200777334789340839930651152395729451375400825) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt38 : ((-9210583853853287266223350011491273563275542471106021871638821459709933293985763000959084754121944551228574362735030657113070614725 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (87742929442972870731222651130438918507426828800112120082502767773242643705664196941631109764501426507815559806100922036360204219818115234375 : Int) * ((63 * 2 ^ 429 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (-36188466062603251487601026453140004503607581525311780183066755379670247932057953852269705189933389268459810650460792574253772123754069766664032368855869575 : Int) * ((63 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G031082P06AtanDown * q11EdgeS002G031082P06AtanH0) + (((-q11EdgeS002G031082P06AtanDown) * q11EdgeS002G031082P06AtanP6) / (13 : Rat))) = N3.frac (-36188466062603251487601026453140004503607581525311780183066755379670247932057953852269705189933389268459810650460792574253772123754069766664032368855869575) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-116383782349 : Int) * 549755813888 - (-58191891175 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G031082P06AtanUp - q11EdgeS002G031082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt48 : ((-36188466062603251487601026453140004503607581525311780183066755379670247932057953852269705189933389268459810650460792574253772123754069766664032368855869575 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 507 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (-36188466062291152847133643929030931245404382891961181809184600671106570008482126282189945907355443626564180776879262025353817042680904252493947272949393543 : Int) * ((819 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G031082P06AtanDown * q11EdgeS002G031082P06AtanH0) + (((-q11EdgeS002G031082P06AtanDown) * q11EdgeS002G031082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G031082P06AtanUp - q11EdgeS002G031082P06AtanDown)) = N3.frac (-36188466062291152847133643929030931245404382891961181809184600671106570008482126282189945907355443626564180776879262025353817042680904252493947272949393543) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G031082P06AtanSeries.lo = N3.frac (-36188466062614307096710841034852138557650016829043715963495569506800643280797382425376618878748034788290137830200777334789340839930651152395729451375400825) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4fcf8f4e5e09599e
  have hBridge53 : q11EdgeS002G031082P06AtanSeries.hi = N3.frac (-36188466062291152847133643929030931245404382891961181809184600671106570008482126282189945907355443626564180776879262025353817042680904252493947272949393543) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_57ec8f3d4b5bdd0a
  have hInt54 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt56 : (-36188466062614307096710841034852138557650016829043715963495569506800643280797382425376618878748034788290137830200777334789340839930651152395729451375400825 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (-36188466062614307096710841034852138557650016829043715963495569506800643280797382425376618878748034788290137830200777334789340839930651152395729451375400825 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G031082P06AtanDown * q11EdgeS002G031082P06AtanH0) - (((-q11EdgeS002G031082P06AtanDown) * q11EdgeS002G031082P06AtanP6) / (13 : Rat))) = q11EdgeS002G031082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt60 : (-36188466062291152847133643929030931245404382891961181809184600671106570008482126282189945907355443626564180776879262025353817042680904252493947272949393543 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (-36188466062291152847133643929030931245404382891961181809184600671106570008482126282189945907355443626564180776879262025353817042680904252493947272949393543 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G031082P06AtanDown * q11EdgeS002G031082P06AtanH0) + (((-q11EdgeS002G031082P06AtanDown) * q11EdgeS002G031082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G031082P06AtanUp - q11EdgeS002G031082P06AtanDown)) = q11EdgeS002G031082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3212e5ab6f78f593 : q11EdgeS002G031082P06AtanShifted.lo = N3.frac (22829748482827386664550019961773895572768622045988928601178268188350843171542259232628489608782417589063802382859037957256424940364117574451228171379344994781877233503027) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G031082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_894e88865fc52a10 : q11EdgeS002G031082P06AtanShifted.hi = N3.frac (22829748482981478618906933182291599583388777066549286602391970806776043828594051827818147186145422677679698128116860794437710466158465172827434905704011874936073530389709) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G031082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P06AtanShifted_exact : atanS q11EdgeS002G031082P06AtanReduced = q11EdgeS002G031082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G031082P06AtanReduced q11EdgeS002G031082P06AtanRatio q11EdgeS002G031082P06AtanIndex q11EdgeS002G031082P06AtanSeries q11EdgeS002G031082P06AtanShifted
    q11EdgeS002G031082P06AtanIndex_exact q11EdgeS002G031082P06AtanRatio_exact q11EdgeS002G031082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G031082P06AtanSeries.lo = N3.frac (-36188466062614307096710841034852138557650016829043715963495569506800643280797382425376618878748034788290137830200777334789340839930651152395729451375400825) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4fcf8f4e5e09599e
  have hBridge9 : q11EdgeS002G031082P06AtanSeries.hi = N3.frac (-36188466062291152847133643929030931245404382891961181809184600671106570008482126282189945907355443626564180776879262025353817042680904252493947272949393543) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_57ec8f3d4b5bdd0a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt12 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((819 * 2 ^ 507 : Nat) : Int) + (-36188466062614307096710841034852138557650016829043715963495569506800643280797382425376618878748034788290137830200777334789340839930651152395729451375400825 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (22829748482827386664550019961773895572768622045988928601178268188350843171542259232628489608782417589063802382859037957256424940364117574451228171379344994781877233503027 : Int) * 1000000000000000000000 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G031082P06AtanSeries.lo) = N3.frac (22829748482827386664550019961773895572768622045988928601178268188350843171542259232628489608782417589063802382859037957256424940364117574451228171379344994781877233503027) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt17 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((819 * 2 ^ 507 : Nat) : Int) + (-36188466062291152847133643929030931245404382891961181809184600671106570008482126282189945907355443626564180776879262025353817042680904252493947272949393543 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (22829748482981478618906933182291599583388777066549286602391970806776043828594051827818147186145422677679698128116860794437710466158465172827434905704011874936073530389709 : Int) * 1000000000000000000000 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G031082P06AtanSeries.hi) = N3.frac (22829748482981478618906933182291599583388777066549286602391970806776043828594051827818147186145422677679698128116860794437710466158465172827434905704011874936073530389709) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G031082P06AtanShifted.lo = N3.frac (22829748482827386664550019961773895572768622045988928601178268188350843171542259232628489608782417589063802382859037957256424940364117574451228171379344994781877233503027) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3212e5ab6f78f593
  have hBridge21 : q11EdgeS002G031082P06AtanShifted.hi = N3.frac (22829748482981478618906933182291599583388777066549286602391970806776043828594051827818147186145422677679698128116860794437710466158465172827434905704011874936073530389709) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_894e88865fc52a10
  have hInt22 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (22829748482827386664550019961773895572768622045988928601178268188350843171542259232628489608782417589063802382859037957256424940364117574451228171379344994781877233503027 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (22829748482827386664550019961773895572768622045988928601178268188350843171542259232628489608782417589063802382859037957256424940364117574451228171379344994781877233503027 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G031082P06AtanSeries.lo) = q11EdgeS002G031082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (22829748482981478618906933182291599583388777066549286602391970806776043828594051827818147186145422677679698128116860794437710466158465172827434905704011874936073530389709 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (22829748482981478618906933182291599583388777066549286602391970806776043828594051827818147186145422677679698128116860794437710466158465172827434905704011874936073530389709 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G031082P06AtanSeries.hi) = q11EdgeS002G031082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G031082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_785c9cd39a39a3b2 : q11EdgeS002G031082P06AtanPositive.lo = N3.frac (234198982190630214939919511995547072923374282392034770547463568152215179917241149395199940834316750523299936393343689347721260763641473741047562563874012629497130923313971) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G031082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f0a0361a78536ff6 : q11EdgeS002G031082P06AtanPositive.hi = N3.frac (234198982190784306895094573076131592177994926414579321574087863371870016213510109846368215836989639785636961962092392160704113731544119587152208303664707383464399749526733) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G031082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P06AtanPositive_exact : atanP q11EdgeS002G031082P06AtanMagnitude = q11EdgeS002G031082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G031082P06AtanMagnitude q11EdgeS002G031082P06AtanReduced q11EdgeS002G031082P06AtanShifted q11EdgeS002G031082P06AtanPositive
    q11EdgeS002G031082P06AtanReduced_exact q11EdgeS002G031082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P06AtanMagnitude = N3.frac (3727857981668062123) (523515526000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (523515526000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523515525999999999 rfl
  have hInt7 : (1 : Int) * 523515526000000000 < (3727857981668062123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3204342455668062122 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G031082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G031082P06AtanShifted.lo = N3.frac (22829748482827386664550019961773895572768622045988928601178268188350843171542259232628489608782417589063802382859037957256424940364117574451228171379344994781877233503027) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3212e5ab6f78f593
  have hBridge24 : q11EdgeS002G031082P06AtanShifted.hi = N3.frac (22829748482981478618906933182291599583388777066549286602391970806776043828594051827818147186145422677679698128116860794437710466158465172827434905704011874936073530389709) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_894e88865fc52a10
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) - (22829748482981478618906933182291599583388777066549286602391970806776043828594051827818147186145422677679698128116860794437710466158465172827434905704011874936073530389709 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (234198982190630214939919511995547072923374282392034770547463568152215179917241149395199940834316750523299936393343689347721260763641473741047562563874012629497130923313971 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G031082P06AtanShifted.hi) = N3.frac (234198982190630214939919511995547072923374282392034770547463568152215179917241149395199940834316750523299936393343689347721260763641473741047562563874012629497130923313971) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) - (22829748482827386664550019961773895572768622045988928601178268188350843171542259232628489608782417589063802382859037957256424940364117574451228171379344994781877233503027 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (234198982190784306895094573076131592177994926414579321574087863371870016213510109846368215836989639785636961962092392160704113731544119587152208303664707383464399749526733 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G031082P06AtanShifted.lo) = N3.frac (234198982190784306895094573076131592177994926414579321574087863371870016213510109846368215836989639785636961962092392160704113731544119587152208303664707383464399749526733) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G031082P06AtanPositive.lo = N3.frac (234198982190630214939919511995547072923374282392034770547463568152215179917241149395199940834316750523299936393343689347721260763641473741047562563874012629497130923313971) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_785c9cd39a39a3b2
  have hBridge46 : q11EdgeS002G031082P06AtanPositive.hi = N3.frac (234198982190784306895094573076131592177994926414579321574087863371870016213510109846368215836989639785636961962092392160704113731544119587152208303664707383464399749526733) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f0a0361a78536ff6
  have hInt47 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (234198982190630214939919511995547072923374282392034770547463568152215179917241149395199940834316750523299936393343689347721260763641473741047562563874012629497130923313971 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (234198982190630214939919511995547072923374282392034770547463568152215179917241149395199940834316750523299936393343689347721260763641473741047562563874012629497130923313971 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G031082P06AtanShifted.hi) = q11EdgeS002G031082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (234198982190784306895094573076131592177994926414579321574087863371870016213510109846368215836989639785636961962092392160704113731544119587152208303664707383464399749526733 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (234198982190784306895094573076131592177994926414579321574087863371870016213510109846368215836989639785636961962092392160704113731544119587152208303664707383464399749526733 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G031082P06AtanShifted.lo) = q11EdgeS002G031082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G031082P06AtanValue_exact : atanI q11EdgeS002G031082P06AtanArgument = q11EdgeS002G031082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G031082P06AtanArgument q11EdgeS002G031082P06AtanMagnitude q11EdgeS002G031082P06AtanPositive q11EdgeS002G031082P06AtanValue
    q11EdgeS002G031082P06AtanMagnitude_exact q11EdgeS002G031082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P06AtanArgument = N3.frac (3727857981668062123) (523515526000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (523515526000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523515525999999999 rfl
  have hInt7 : (0 : Int) * 523515526000000000 ≤ (3727857981668062123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3727857981668062123 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G031082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G031082P06AtanPositive.lo = N3.frac (234198982190630214939919511995547072923374282392034770547463568152215179917241149395199940834316750523299936393343689347721260763641473741047562563874012629497130923313971) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_785c9cd39a39a3b2
  have hBridge10 : q11EdgeS002G031082P06AtanPositive.hi = N3.frac (234198982190784306895094573076131592177994926414579321574087863371870016213510109846368215836989639785636961962092392160704113731544119587152208303664707383464399749526733) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f0a0361a78536ff6
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1573703951941 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) ≤ (234198982190630214939919511995547072923374282392034770547463568152215179917241149395199940834316750523299936393343689347721260763641473741047562563874012629497130923313971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 58380005185310084841209313127710007799505244721382789678391770324296987862808291095783030530586305309045414024297283182444502423985000418972911258916413814730082532458496 rfl
  have hInt13 : (234198982190630214939919511995547072923374282392034770547463568152215179917241149395199940834316750523299936393343689347721260763641473741047562563874012629497130923313971 : Int) * 1099511627776 < ((1573703951941 : Int)+1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 105249566828052963958888487269128597282613275524544338165041800871426497199168543648442934167589689851268074397362366363243298669220574343641594606299586185269917467541503 rfl
  have hBridge14 : (rdn q11EdgeS002G031082P06AtanPositive.lo) = N3.frac (1573703951941) 1099511627776 := root129_rdn_cert (1573703951941 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1573703951943 : Int)-1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) < (234198982190784306895094573076131592177994926414579321574087863371870016213510109846368215836989639785636961962092392160704113731544119587152208303664707383464399749526733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 64176329633664871794821787925229921318790465238226413186422724110065203968228865430436289529585183157750350993884406351867516278543251849448927866195994748904886457335807 rfl
  have hInt17 : (234198982190784306895094573076131592177994926414579321574087863371870016213510109846368215836989639785636961962092392160704113731544119587152208303664707383464399749526733 : Int) * 1099511627776 ≤ (1573703951943 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 99453242379698177005276012471608683763328055007700714657010847085658281093747969313789675168590812002563137427775243193820284814662322913165577999020005251095113542664192 rfl
  have hBridge18 : (rup q11EdgeS002G031082P06AtanPositive.hi) = N3.frac (1573703951943) 1099511627776 := root129_rup_cert (1573703951943 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G031082P06AtanValue.lo = N3.frac (1573703951941) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G031082P06AtanValue.hi = N3.frac (1573703951943) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1573703951941 : Int) * 1099511627776 = (1573703951941 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G031082P06AtanPositive.lo) = q11EdgeS002G031082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1573703951943 : Int) * 1099511627776 = (1573703951943 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G031082P06AtanPositive.hi) = q11EdgeS002G031082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G031082P06 : EV := ⟨⟨((-44016269925 : Rat) / 68719476736), ((-704260318797 : Rat) / 1099511627776)⟩, ⟨((742053424517 : Rat) / 2199023255552), ((742053424519 : Rat) / 2199023255552)⟩, ⟨((1573703951941 : Rat) / 1099511627776), ((1573703951943 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G031082P06AtU_exact : edge q11EdgeS002G031082P06U q11EdgeS002G031082Y = q11EdgeS002G031082P06 := by
  refine q11Edge082_exact q11EdgeS002G031082P06U q11EdgeS002G031082Y q11EdgeS002G031082P06LogArgument q11EdgeS002G031082P06AtanArgument q11EdgeS002G031082P06LogValue q11EdgeS002G031082P06AtanValue q11EdgeS002G031082P06
    q11EdgeS002G031082P06LogArgument_exact q11EdgeS002G031082P06AtanArgument_exact q11EdgeS002G031082P06LogValue_exact q11EdgeS002G031082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P06U = N3.frac (11183573945004186369) (8058795039989405000) := rfl
  have hBridge5 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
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
  have hInt17 : 0 < (8058795039989405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8058795039989404999 rfl
  have hInt18 : (0 : Int) * 8058795039989405000 ≤ (11183573945004186369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11183573945004186369 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G031082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1611759007997881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1611759007997880 rfl
  have hInt22 : (0 : Int) * 1611759007997881 ≤ (314109315600000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 314109315600000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G031082P06LogValue.lo = N3.frac (742053424517) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G031082P06LogValue.hi = N3.frac (742053424519) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (742053424517 : Int) * (2199023255552 : Int) = (742053424517 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P06LogValue.lo) = N3.frac (742053424517) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (742053424519 : Int) * (2199023255552 : Int) = (742053424519 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P06LogValue.hi) = N3.frac (742053424519) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G031082P06AtanValue.lo = N3.frac (1573703951941) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G031082P06AtanValue.hi = N3.frac (1573703951943) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((742053424517 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1456969831035 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1456969831035) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3544295540932762282137485312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11183573945004186369 : Int) * (-1456969831035 : Int) * (3544295540932762282137485312000 : Int) = (-3258825968204035559281916032383 : Int) * 8058795039989405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P06LogValue.lo) - (1 : Rat))) = N3.frac (-3258825968204035559281916032383) (3544295540932762282137485312000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (314109315600000 : Int) * (1573703951941 : Int) * (13844904456768602664599552 : Int) = (3861836494540646887340625 : Int) * 1611759007997881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G031082Y * q11EdgeS002G031082P06AtanValue.lo) = N3.frac (3861836494540646887340625) (13844904456768602664599552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3544295540932762282137485312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3544295540932762282137485312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3258825968204035559281916032383 : Int) * 13844904456768602664599552 + (3861836494540646887340625 : Int) * 3544295540932762282137485312000) * (3544295540932762282137485312000 : Int) = (-2270195825601629956122716032383 : Int) * 3544295540932762282137485312000 * 13844904456768602664599552 := rfl
  have hBridge57 : ((q11EdgeS002G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P06AtanValue.lo)) = N3.frac (-2270195825601629956122716032383) (3544295540932762282137485312000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((742053424519 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1456969831033 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1456969831033) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17721477704663811410687426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (11183573945004186369 : Int) * (-1456969831033 : Int) * (17721477704663811410687426560000 : Int) = (-16294129840997810648519571789177 : Int) * 8058795039989405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P06LogValue.hi) - (1 : Rat))) = N3.frac (-16294129840997810648519571789177) (17721477704663811410687426560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (314109315600000 : Int) * (1573703951943 : Int) * (13844904456768602664599552 : Int) = (3861836494545554845396875 : Int) * 1611759007997881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G031082Y * q11EdgeS002G031082P06AtanValue.hi) = N3.frac (3861836494545554845396875) (13844904456768602664599552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17721477704663811410687426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17721477704663811410687426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-16294129840997810648519571789177 : Int) * 13844904456768602664599552 + (3861836494545554845396875 : Int) * 17721477704663811410687426560000) * (17721477704663811410687426560000 : Int) = (-11350979127979500446411571789177 : Int) * 17721477704663811410687426560000 * 13844904456768602664599552 := rfl
  have hBridge77 : ((q11EdgeS002G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P06AtanValue.hi)) = N3.frac (-11350979127979500446411571789177) (17721477704663811410687426560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3544295540932762282137485312000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-704260318800 : Int) * 3544295540932762282137485312000 ≤ (-2270195825601629956122716032383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1197246607469988883792807329792 rfl
  have hInt80 : (-2270195825601629956122716032383 : Int) * 1099511627776 < ((-704260318800 : Int)+1) * 3544295540932762282137485312000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2347048933462773398344677982207 rfl
  have hBridge81 : (rdn ((q11EdgeS002G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P06AtanValue.lo))) = N3.frac (-704260318800) 1099511627776 := root129_rdn_cert (-704260318800 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17721477704663811410687426560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-704260318797 : Int)-1) * 17721477704663811410687426560000 < (-11350979127979500446411571789177 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2043553711171177515128505499647 rfl
  have hInt84 : (-11350979127979500446411571789177 : Int) * 1099511627776 ≤ (-704260318797 : Int) * 17721477704663811410687426560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15677923993492633895558921060352 rfl
  have hBridge85 : (rup ((q11EdgeS002G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P06AtanValue.hi))) = N3.frac (-704260318797) 1099511627776 := root129_rup_cert (-704260318797 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G031082P06.g.lo = N3.frac (-44016269925) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-704260318800 : Int) * 68719476736 = (-44016269925 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P06AtanValue.lo))) = q11EdgeS002G031082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G031082P06.g.hi = N3.frac (-704260318797) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-704260318797 : Int) * 1099511627776 = (-704260318797 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P06AtanValue.hi))) = q11EdgeS002G031082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G031082P06.l.lo = N3.frac (742053424517) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (742053424517 : Int) * 2199023255552 = (742053424517 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P06LogValue.lo) = q11EdgeS002G031082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G031082P06.l.hi = N3.frac (742053424519) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (742053424519 : Int) * 2199023255552 = (742053424519 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P06LogValue.hi) = q11EdgeS002G031082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G031082P06.a.lo = N3.frac (1573703951941) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1573703951941 : Int) * 1099511627776 = (1573703951941 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G031082P06AtanValue.lo = q11EdgeS002G031082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G031082P06.a.hi = N3.frac (1573703951943) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1573703951943 : Int) * 1099511627776 = (1573703951943 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G031082P06AtanValue.hi = q11EdgeS002G031082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G031082P06_exact : edge (q11EdgeS002G031082X - pinnedEdge 6) q11EdgeS002G031082Y = q11EdgeS002G031082P06 := by
  rw [q11EdgeS002G031082P06U_exact]
  exact q11EdgeS002G031082P06AtU_exact

end Li2Lean.P0.Q11Data
end
