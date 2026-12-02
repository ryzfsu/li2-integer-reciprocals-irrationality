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
def q11EdgeS002G031082P00U : Rat := ((17227670224996240119 : Rat) / 8058795039989405000)
def q11EdgeS002G031082P00LogArgument : Rat := ((299259237934889512729093527686705134161 : Rat) / 64944177496557835733102512254025000000)
def q11EdgeS002G031082P00AtanArgument : Rat := ((5742556741665413373 : Rat) / 523515526000000000)
theorem q11EdgeS002G031082P00U_exact : q11EdgeS002G031082X - pinnedEdge 0 = q11EdgeS002G031082P00U := by
  have hBridge1 : q11EdgeS002G031082X = N3.frac (19242368984993591369) (8058795039989405000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19242368984993591369 : Int) * 32 - (8 : Int) * 8058795039989405000) * (8058795039989405000 : Int) = (17227670224996240119 : Int) * 8058795039989405000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G031082X - pinnedEdge 0) = N3.frac (17227670224996240119) (8058795039989405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G031082P00U = N3.frac (17227670224996240119) (8058795039989405000) := rfl
  have hInt9 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17227670224996240119 : Int) * 8058795039989405000 = (17227670224996240119 : Int) * 8058795039989405000 := rfl
  have hBridge12 : (q11EdgeS002G031082X - pinnedEdge 0) = q11EdgeS002G031082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G031082P00LogArgument_exact : q11EdgeS002G031082P00U ^ 2 + q11EdgeS002G031082Y ^ 2 = q11EdgeS002G031082P00LogArgument := by
  have hBridge1 : q11EdgeS002G031082P00U = N3.frac (17227670224996240119) (8058795039989405000) := rfl
  have hInt2 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17227670224996240119 : Int) * (17227670224996240119 : Int) * (64944177496557835733102512254025000000 : Int) = (296792621381222002645093527686705134161 : Int) * 8058795039989405000 * 8058795039989405000 := rfl
  have hBridge6 : (q11EdgeS002G031082P00U * q11EdgeS002G031082P00U) = N3.frac (296792621381222002645093527686705134161) (64944177496557835733102512254025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P00U ^ 2) = (q11EdgeS002G031082P00U * q11EdgeS002G031082P00U) := pow_two q11EdgeS002G031082P00U
  have hBridge8 : (q11EdgeS002G031082P00U ^ 2) = N3.frac (296792621381222002645093527686705134161) (64944177496557835733102512254025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((296792621381222002645093527686705134161 : Int) * 2597767099862313429324100490161 + (98664662146700403360000000000 : Int) * 64944177496557835733102512254025000000) * (64944177496557835733102512254025000000 : Int) = (299259237934889512729093527686705134161 : Int) * 64944177496557835733102512254025000000 * 2597767099862313429324100490161 := rfl
  have hBridge21 : ((q11EdgeS002G031082P00U ^ 2) + (q11EdgeS002G031082Y ^ 2)) = N3.frac (299259237934889512729093527686705134161) (64944177496557835733102512254025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G031082P00LogArgument = N3.frac (299259237934889512729093527686705134161) (64944177496557835733102512254025000000) := rfl
  have hInt23 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (299259237934889512729093527686705134161 : Int) * 64944177496557835733102512254025000000 = (299259237934889512729093527686705134161 : Int) * 64944177496557835733102512254025000000 := rfl
  have hBridge26 : ((q11EdgeS002G031082P00U ^ 2) + (q11EdgeS002G031082Y ^ 2)) = q11EdgeS002G031082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G031082P00AtanArgument_exact : q11EdgeS002G031082P00U / q11EdgeS002G031082Y = q11EdgeS002G031082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G031082P00U = N3.frac (17227670224996240119) (8058795039989405000) := rfl
  have hBridge2 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523515526000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (314109315600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17227670224996240119 : Int) * 1611759007997881 * (523515526000000000 : Int) = (5742556741665413373 : Int) * 8058795039989405000 * (314109315600000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G031082P00U / q11EdgeS002G031082Y) = N3.frac (5742556741665413373) (523515526000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G031082P00AtanArgument = N3.frac (5742556741665413373) (523515526000000000) := rfl
  have hInt10 : (523515526000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (523515526000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5742556741665413373 : Int) * 523515526000000000 = (5742556741665413373 : Int) * 523515526000000000 := rfl
  have hBridge13 : (q11EdgeS002G031082P00U / q11EdgeS002G031082Y) = q11EdgeS002G031082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G031082P00LogK : Int := 2
def q11EdgeS002G031082P00LogDown : Rat := ((633311223023 : Rat) / 549755813888)
def q11EdgeS002G031082P00LogUp : Rat := ((1266622446047 : Rat) / 1099511627776)
def q11EdgeS002G031082P00LogY : Rat := ((83555409135 : Rat) / 1183067036911)
theorem q11EdgeS002G031082P00LogK_exact : logRed q11EdgeS002G031082P00LogArgument = q11EdgeS002G031082P00LogK := by
  have hBridge1 : q11EdgeS002G031082P00LogArgument = N3.frac (299259237934889512729093527686705134161) (64944177496557835733102512254025000000) := rfl
  have hInt2 : (64944177496557835733102512254025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-18100247025048850549873439954946764559 : Int) * 299259237934889512729093527686705134161 + (83404953915021305441197076859109542199 : Int) * 64944177496557835733102512254025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G031082P00LogArgument.num = (299259237934889512729093527686705134161 : Int) ∧ q11EdgeS002G031082P00LogArgument.den = (64944177496557835733102512254025000000 : Nat) := N3.canonical hInt2 (-18100247025048850549873439954946764559) (83404953915021305441197076859109542199) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 127 ≤ 299259237934889512729093527686705134161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (299259237934889512729093527686705134161 : Nat) < 2 ^ (127 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 299259237934889512729093527686705134161 = 127 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64944177496557835733102512254025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64944177496557835733102512254025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64944177496557835733102512254025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (259776709986231342932410049016100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (299259237934889512729093527686705134161 : Int) * 1 * (259776709986231342932410049016100000000 : Int) = (299259237934889512729093527686705134161 : Int) * 64944177496557835733102512254025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G031082P00LogArgument / pow2z (2 : Int)) = N3.frac (299259237934889512729093527686705134161) (259776709986231342932410049016100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (259776709986231342932410049016100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259776709986231342932410049016099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (299259237934889512729093527686705134161 : Int) * 3 ≤ (4 : Int) * 259776709986231342932410049016100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141329126140256833542359613004284597517 rfl
  have hBridge42 : (q11EdgeS002G031082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (259776709986231342932410049016100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259776709986231342932410049016099999999 rfl
  have hInt45 : (2 : Int) * 259776709986231342932410049016100000000 ≤ (299259237934889512729093527686705134161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 378224293832205852322460485027915402483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G031082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (127 : Int) - 125 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G031082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G031082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 299259237934889512729093527686705134161 : Int) - (Nat.log2 64944177496557835733102512254025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G031082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G031082P00LogDown_exact : rdn (q11EdgeS002G031082P00LogArgument / pow2z q11EdgeS002G031082P00LogK) = q11EdgeS002G031082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G031082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G031082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G031082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P00LogArgument = N3.frac (299259237934889512729093527686705134161) (64944177496557835733102512254025000000) := rfl
  have hInt10 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (259776709986231342932410049016100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (299259237934889512729093527686705134161 : Int) * 1 * (259776709986231342932410049016100000000 : Int) = (299259237934889512729093527686705134161 : Int) * 64944177496557835733102512254025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P00LogArgument / pow2z q11EdgeS002G031082P00LogK) = N3.frac (299259237934889512729093527686705134161) (259776709986231342932410049016100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (259776709986231342932410049016100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1266622446046 : Int) * 259776709986231342932410049016100000000 ≤ (299259237934889512729093527686705134161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 252958277196426005111948180156974055936 rfl
  have hInt18 : (299259237934889512729093527686705134161 : Int) * 1099511627776 < ((1266622446046 : Int)+1) * 259776709986231342932410049016100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6818432789805337820461868859125944063 rfl
  have hBridge19 : (rdn (q11EdgeS002G031082P00LogArgument / pow2z q11EdgeS002G031082P00LogK)) = N3.frac (1266622446046) 1099511627776 := root129_rdn_cert (1266622446046 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G031082P00LogDown = N3.frac (633311223023) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1266622446046 : Int) * 549755813888 = (633311223023 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G031082P00LogArgument / pow2z q11EdgeS002G031082P00LogK)) = q11EdgeS002G031082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G031082P00LogUp_exact : rup (q11EdgeS002G031082P00LogArgument / pow2z q11EdgeS002G031082P00LogK) = q11EdgeS002G031082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G031082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G031082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G031082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P00LogArgument = N3.frac (299259237934889512729093527686705134161) (64944177496557835733102512254025000000) := rfl
  have hInt10 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (259776709986231342932410049016100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (299259237934889512729093527686705134161 : Int) * 1 * (259776709986231342932410049016100000000 : Int) = (299259237934889512729093527686705134161 : Int) * 64944177496557835733102512254025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P00LogArgument / pow2z q11EdgeS002G031082P00LogK) = N3.frac (299259237934889512729093527686705134161) (259776709986231342932410049016100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (259776709986231342932410049016100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1266622446047 : Int)-1) * 259776709986231342932410049016100000000 < (299259237934889512729093527686705134161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252958277196426005111948180156974055935 rfl
  have hInt18 : (299259237934889512729093527686705134161 : Int) * 1099511627776 ≤ (1266622446047 : Int) * 259776709986231342932410049016100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6818432789805337820461868859125944064 rfl
  have hBridge19 : (rup (q11EdgeS002G031082P00LogArgument / pow2z q11EdgeS002G031082P00LogK)) = N3.frac (1266622446047) 1099511627776 := root129_rup_cert (1266622446047 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G031082P00LogUp = N3.frac (1266622446047) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1266622446047 : Int) * 1099511627776 = (1266622446047 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G031082P00LogArgument / pow2z q11EdgeS002G031082P00LogK)) = q11EdgeS002G031082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G031082P00LogY_exact : logCoordinate q11EdgeS002G031082P00LogDown = q11EdgeS002G031082P00LogY := by
  have hBridge1 : q11EdgeS002G031082P00LogDown = N3.frac (633311223023) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((633311223023 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (83555409135 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G031082P00LogDown - (1 : Rat)) = N3.frac (83555409135) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((633311223023 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1183067036911 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G031082P00LogDown + (1 : Rat)) = N3.frac (1183067036911) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83555409135 : Int) * 549755813888 * (1183067036911 : Int) = (83555409135 : Int) * 549755813888 * (1183067036911 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G031082P00LogDown - (1 : Rat)) / (q11EdgeS002G031082P00LogDown + (1 : Rat))) = N3.frac (83555409135) (1183067036911) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G031082P00LogDown = ((q11EdgeS002G031082P00LogDown - (1 : Rat)) / (q11EdgeS002G031082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G031082P00LogDown = N3.frac (83555409135) (1183067036911) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G031082P00LogY = N3.frac (83555409135) (1183067036911) := rfl
  have hInt23 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83555409135 : Int) * 1183067036911 = (83555409135 : Int) * 1183067036911 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G031082P00LogDown = q11EdgeS002G031082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G031082P00LogH0 : Rat := ((37663028561554137269273089616259297547404211657634305612071661420536206640041148463938082810678114015733656152031874443732 : Rat) / 37600323410230747196493499094885633665948696485603285141612748680946302052295300112899239254623559611692482582392896975207)
def q11EdgeS002G031082P00LogH1 : Rat := ((26944822980548780902754798021071148806395253793561554046829417043667152966578744537255290218531687 : Rat) / 80592407057656597187215145543926042409639547951163563675782218179406036539854525686375933979479701)
def q11EdgeS002G031082P00LogH2 : Rat := ((19262150145882935802634394530734036273688909903110920196438101720763864352 : Rat) / 95967497177604688308357314380978182375743918562902953573486395947721453635)
def q11EdgeS002G031082P00LogH3 : Rat := ((1966644631425431667029051393245091613725604073541 : Rat) / 13713094100209431829470375006200538070113905311687)
def q11EdgeS002G031082P00LogH4 : Rat := ((1405359755421869361243196 : Rat) / 12596828524428360927797289)
def q11EdgeS002G031082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G031082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G031082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G031082P00LogP1 : Rat := ((6981506395717241448225 : Rat) / 1399647613825373436421921)
def q11EdgeS002G031082P00LogP2 : Rat := ((48741431553440747540598233092801895355650625 : Rat) / 1959013442887061689924339286600076867159129330241)
def q11EdgeS002G031082P00LogP3 : Rat := ((340288616126760738164216639710842344579952990071158630712126390625 : Rat) / 2741928490788705380238780410885090925021254816082941530671039884220612961)
def q11EdgeS002G031082P00LogP4 : Rat := ((2375727149878749323973637992325629550060582997442345447277210662292379042356117062890625 : Rat) / 3837733669412218913676911692567906781411407045293503032180105627590763644754977413636949237118081)
def q11EdgeS002G031082P00LogP5 : Rat := ((16586154291357581861490366253114935451486448808342311069538340896102271602434204484659655641422180279775390625 : Rat) / 5371474772890106742356214156412233380849813783657612163087535525849471721756471444699891322089079944527497511770413853601)
def q11EdgeS002G031082P00LogP6 : Rat := ((115796342265465928322147606842683452172834677831883508853318981316887168072905433718231265518939859726578214694563683724590087890625 : Rat) / 7518171848598827605208046199737073036576844504864388596204414088825467839871946795249774140184440395482553763613395871261154307565343126561187521)
theorem q11EdgeS002G031082P00LogH6_exact : hsum (q11EdgeS002G031082P00LogY ^ 2) 6 0 = q11EdgeS002G031082P00LogH6 := by
  have hBridge1 : q11EdgeS002G031082P00LogY = N3.frac (83555409135) (1183067036911) := rfl
  have hInt2 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83555409135 : Int) * (83555409135 : Int) * (1399647613825373436421921 : Int) = (6981506395717241448225 : Int) * 1183067036911 * 1183067036911 := rfl
  have hBridge6 : (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogY) = N3.frac (6981506395717241448225) (1399647613825373436421921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P00LogY ^ 2) = (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogY) := pow_two q11EdgeS002G031082P00LogY
  have hBridge8 : (q11EdgeS002G031082P00LogY ^ 2) = N3.frac (6981506395717241448225) (1399647613825373436421921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G031082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G031082P00LogH5_exact : hsum (q11EdgeS002G031082P00LogY ^ 2) 5 1 = q11EdgeS002G031082P00LogH5 := by
  have hBridge1 : q11EdgeS002G031082P00LogY = N3.frac (83555409135) (1183067036911) := rfl
  have hInt2 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83555409135 : Int) * (83555409135 : Int) * (1399647613825373436421921 : Int) = (6981506395717241448225 : Int) * 1183067036911 * 1183067036911 := rfl
  have hBridge6 : (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogY) = N3.frac (6981506395717241448225) (1399647613825373436421921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P00LogY ^ 2) = (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogY) := pow_two q11EdgeS002G031082P00LogY
  have hBridge8 : (q11EdgeS002G031082P00LogY ^ 2) = N3.frac (6981506395717241448225) (1399647613825373436421921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6981506395717241448225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1399647613825373436421921 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G031082P00LogY ^ 2) * q11EdgeS002G031082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G031082P00LogY ^ 2) * q11EdgeS002G031082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G031082P00LogY ^ 2) * q11EdgeS002G031082P00LogH6)) = q11EdgeS002G031082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P00LogY ^ 2) 5 0 q11EdgeS002G031082P00LogH6 q11EdgeS002G031082P00LogH5 q11EdgeS002G031082P00LogH6_exact hBridge32
theorem q11EdgeS002G031082P00LogH4_exact : hsum (q11EdgeS002G031082P00LogY ^ 2) 4 2 = q11EdgeS002G031082P00LogH4 := by
  have hBridge1 : q11EdgeS002G031082P00LogY = N3.frac (83555409135) (1183067036911) := rfl
  have hInt2 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83555409135 : Int) * (83555409135 : Int) * (1399647613825373436421921 : Int) = (6981506395717241448225 : Int) * 1183067036911 * 1183067036911 := rfl
  have hBridge6 : (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogY) = N3.frac (6981506395717241448225) (1399647613825373436421921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P00LogY ^ 2) = (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogY) := pow_two q11EdgeS002G031082P00LogY
  have hBridge8 : (q11EdgeS002G031082P00LogY ^ 2) = N3.frac (6981506395717241448225) (1399647613825373436421921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P00LogH4 = N3.frac (1405359755421869361243196) (12596828524428360927797289) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6981506395717241448225 : Int) * (1 : Int) * (1399647613825373436421921 : Int) = (634682399610658313475 : Int) * 1399647613825373436421921 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G031082P00LogY ^ 2) * q11EdgeS002G031082P00LogH5) = N3.frac (634682399610658313475) (1399647613825373436421921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12596828524428360927797289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1399647613825373436421921 + (634682399610658313475 : Int) * 9) * (12596828524428360927797289 : Int) = (1405359755421869361243196 : Int) * 9 * 1399647613825373436421921 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G031082P00LogY ^ 2) * q11EdgeS002G031082P00LogH5)) = N3.frac (1405359755421869361243196) (12596828524428360927797289) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12596828524428360927797289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12596828524428360927797289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1405359755421869361243196 : Int) * 12596828524428360927797289 = (1405359755421869361243196 : Int) * 12596828524428360927797289 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G031082P00LogY ^ 2) * q11EdgeS002G031082P00LogH5)) = q11EdgeS002G031082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P00LogY ^ 2) 4 1 q11EdgeS002G031082P00LogH5 q11EdgeS002G031082P00LogH4 q11EdgeS002G031082P00LogH5_exact hBridge32
theorem q11EdgeS002G031082P00LogH3_exact : hsum (q11EdgeS002G031082P00LogY ^ 2) 3 3 = q11EdgeS002G031082P00LogH3 := by
  have hBridge1 : q11EdgeS002G031082P00LogY = N3.frac (83555409135) (1183067036911) := rfl
  have hInt2 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83555409135 : Int) * (83555409135 : Int) * (1399647613825373436421921 : Int) = (6981506395717241448225 : Int) * 1183067036911 * 1183067036911 := rfl
  have hBridge6 : (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogY) = N3.frac (6981506395717241448225) (1399647613825373436421921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P00LogY ^ 2) = (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogY) := pow_two q11EdgeS002G031082P00LogY
  have hBridge8 : (q11EdgeS002G031082P00LogY ^ 2) = N3.frac (6981506395717241448225) (1399647613825373436421921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P00LogH3 = N3.frac (1966644631425431667029051393245091613725604073541) (13713094100209431829470375006200538070113905311687) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P00LogH4 = N3.frac (1405359755421869361243196) (12596828524428360927797289) := rfl
  have hInt19 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12596828524428360927797289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1959013442887061689924339286600076867159129330241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6981506395717241448225 : Int) * (1405359755421869361243196 : Int) * (1959013442887061689924339286600076867159129330241 : Int) = (1090169791195711014958872377859249509496391900 : Int) * 1399647613825373436421921 * 12596828524428360927797289 := rfl
  have hBridge23 : ((q11EdgeS002G031082P00LogY ^ 2) * q11EdgeS002G031082P00LogH4) = N3.frac (1090169791195711014958872377859249509496391900) (1959013442887061689924339286600076867159129330241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1959013442887061689924339286600076867159129330241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13713094100209431829470375006200538070113905311687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1959013442887061689924339286600076867159129330241 + (1090169791195711014958872377859249509496391900 : Int) * 7) * (13713094100209431829470375006200538070113905311687 : Int) = (1966644631425431667029051393245091613725604073541 : Int) * 7 * 1959013442887061689924339286600076867159129330241 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G031082P00LogY ^ 2) * q11EdgeS002G031082P00LogH4)) = N3.frac (1966644631425431667029051393245091613725604073541) (13713094100209431829470375006200538070113905311687) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13713094100209431829470375006200538070113905311687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13713094100209431829470375006200538070113905311687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1966644631425431667029051393245091613725604073541 : Int) * 13713094100209431829470375006200538070113905311687 = (1966644631425431667029051393245091613725604073541 : Int) * 13713094100209431829470375006200538070113905311687 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G031082P00LogY ^ 2) * q11EdgeS002G031082P00LogH4)) = q11EdgeS002G031082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P00LogY ^ 2) 3 2 q11EdgeS002G031082P00LogH4 q11EdgeS002G031082P00LogH3 q11EdgeS002G031082P00LogH4_exact hBridge32
theorem q11EdgeS002G031082P00LogH2_exact : hsum (q11EdgeS002G031082P00LogY ^ 2) 2 4 = q11EdgeS002G031082P00LogH2 := by
  have hBridge1 : q11EdgeS002G031082P00LogY = N3.frac (83555409135) (1183067036911) := rfl
  have hInt2 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83555409135 : Int) * (83555409135 : Int) * (1399647613825373436421921 : Int) = (6981506395717241448225 : Int) * 1183067036911 * 1183067036911 := rfl
  have hBridge6 : (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogY) = N3.frac (6981506395717241448225) (1399647613825373436421921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P00LogY ^ 2) = (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogY) := pow_two q11EdgeS002G031082P00LogY
  have hBridge8 : (q11EdgeS002G031082P00LogY ^ 2) = N3.frac (6981506395717241448225) (1399647613825373436421921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P00LogH2 = N3.frac (19262150145882935802634394530734036273688909903110920196438101720763864352) (95967497177604688308357314380978182375743918562902953573486395947721453635) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P00LogH3 = N3.frac (1966644631425431667029051393245091613725604073541) (13713094100209431829470375006200538070113905311687) := rfl
  have hInt19 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13713094100209431829470375006200538070113905311687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19193499435520937661671462876195636475148783712580590714697279189544290727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6981506395717241448225 : Int) * (1966644631425431667029051393245091613725604073541 : Int) * (19193499435520937661671462876195636475148783712580590714697279189544290727 : Int) = (13730142072399628192586330907679959708025238106065896348164506243914725 : Int) * 1399647613825373436421921 * 13713094100209431829470375006200538070113905311687 := rfl
  have hBridge23 : ((q11EdgeS002G031082P00LogY ^ 2) * q11EdgeS002G031082P00LogH3) = N3.frac (13730142072399628192586330907679959708025238106065896348164506243914725) (19193499435520937661671462876195636475148783712580590714697279189544290727) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19193499435520937661671462876195636475148783712580590714697279189544290727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95967497177604688308357314380978182375743918562902953573486395947721453635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19193499435520937661671462876195636475148783712580590714697279189544290727 + (13730142072399628192586330907679959708025238106065896348164506243914725 : Int) * 5) * (95967497177604688308357314380978182375743918562902953573486395947721453635 : Int) = (19262150145882935802634394530734036273688909903110920196438101720763864352 : Int) * 5 * 19193499435520937661671462876195636475148783712580590714697279189544290727 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G031082P00LogY ^ 2) * q11EdgeS002G031082P00LogH3)) = N3.frac (19262150145882935802634394530734036273688909903110920196438101720763864352) (95967497177604688308357314380978182375743918562902953573486395947721453635) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95967497177604688308357314380978182375743918562902953573486395947721453635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95967497177604688308357314380978182375743918562902953573486395947721453635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19262150145882935802634394530734036273688909903110920196438101720763864352 : Int) * 95967497177604688308357314380978182375743918562902953573486395947721453635 = (19262150145882935802634394530734036273688909903110920196438101720763864352 : Int) * 95967497177604688308357314380978182375743918562902953573486395947721453635 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G031082P00LogY ^ 2) * q11EdgeS002G031082P00LogH3)) = q11EdgeS002G031082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P00LogY ^ 2) 2 3 q11EdgeS002G031082P00LogH3 q11EdgeS002G031082P00LogH2 q11EdgeS002G031082P00LogH3_exact hBridge32
theorem q11EdgeS002G031082P00LogH1_exact : hsum (q11EdgeS002G031082P00LogY ^ 2) 1 5 = q11EdgeS002G031082P00LogH1 := by
  have hBridge1 : q11EdgeS002G031082P00LogY = N3.frac (83555409135) (1183067036911) := rfl
  have hInt2 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83555409135 : Int) * (83555409135 : Int) * (1399647613825373436421921 : Int) = (6981506395717241448225 : Int) * 1183067036911 * 1183067036911 := rfl
  have hBridge6 : (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogY) = N3.frac (6981506395717241448225) (1399647613825373436421921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P00LogY ^ 2) = (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogY) := pow_two q11EdgeS002G031082P00LogY
  have hBridge8 : (q11EdgeS002G031082P00LogY ^ 2) = N3.frac (6981506395717241448225) (1399647613825373436421921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P00LogH1 = N3.frac (26944822980548780902754798021071148806395253793561554046829417043667152966578744537255290218531687) (80592407057656597187215145543926042409639547951163563675782218179406036539854525686375933979479701) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P00LogH2 = N3.frac (19262150145882935802634394530734036273688909903110920196438101720763864352) (95967497177604688308357314380978182375743918562902953573486395947721453635) := rfl
  have hInt19 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95967497177604688308357314380978182375743918562902953573486395947721453635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26864135685885532395738381847975347469879849317054521225260739393135345513284841895458644659826567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6981506395717241448225 : Int) * (19262150145882935802634394530734036273688909903110920196438101720763864352 : Int) * (26864135685885532395738381847975347469879849317054521225260739393135345513284841895458644659826567 : Int) = (26895764887749502338805391031933778838468158835677607189559216843935817764634213932215186235040 : Int) * 1399647613825373436421921 * 95967497177604688308357314380978182375743918562902953573486395947721453635 := rfl
  have hBridge23 : ((q11EdgeS002G031082P00LogY ^ 2) * q11EdgeS002G031082P00LogH2) = N3.frac (26895764887749502338805391031933778838468158835677607189559216843935817764634213932215186235040) (26864135685885532395738381847975347469879849317054521225260739393135345513284841895458644659826567) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26864135685885532395738381847975347469879849317054521225260739393135345513284841895458644659826567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (80592407057656597187215145543926042409639547951163563675782218179406036539854525686375933979479701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26864135685885532395738381847975347469879849317054521225260739393135345513284841895458644659826567 + (26895764887749502338805391031933778838468158835677607189559216843935817764634213932215186235040 : Int) * 3) * (80592407057656597187215145543926042409639547951163563675782218179406036539854525686375933979479701 : Int) = (26944822980548780902754798021071148806395253793561554046829417043667152966578744537255290218531687 : Int) * 3 * 26864135685885532395738381847975347469879849317054521225260739393135345513284841895458644659826567 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G031082P00LogY ^ 2) * q11EdgeS002G031082P00LogH2)) = N3.frac (26944822980548780902754798021071148806395253793561554046829417043667152966578744537255290218531687) (80592407057656597187215145543926042409639547951163563675782218179406036539854525686375933979479701) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (80592407057656597187215145543926042409639547951163563675782218179406036539854525686375933979479701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (80592407057656597187215145543926042409639547951163563675782218179406036539854525686375933979479701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26944822980548780902754798021071148806395253793561554046829417043667152966578744537255290218531687 : Int) * 80592407057656597187215145543926042409639547951163563675782218179406036539854525686375933979479701 = (26944822980548780902754798021071148806395253793561554046829417043667152966578744537255290218531687 : Int) * 80592407057656597187215145543926042409639547951163563675782218179406036539854525686375933979479701 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G031082P00LogY ^ 2) * q11EdgeS002G031082P00LogH2)) = q11EdgeS002G031082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P00LogY ^ 2) 1 4 q11EdgeS002G031082P00LogH2 q11EdgeS002G031082P00LogH1 q11EdgeS002G031082P00LogH2_exact hBridge32
theorem q11EdgeS002G031082P00LogH0_exact : hsum (q11EdgeS002G031082P00LogY ^ 2) 0 6 = q11EdgeS002G031082P00LogH0 := by
  have hBridge1 : q11EdgeS002G031082P00LogY = N3.frac (83555409135) (1183067036911) := rfl
  have hInt2 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83555409135 : Int) * (83555409135 : Int) * (1399647613825373436421921 : Int) = (6981506395717241448225 : Int) * 1183067036911 * 1183067036911 := rfl
  have hBridge6 : (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogY) = N3.frac (6981506395717241448225) (1399647613825373436421921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P00LogY ^ 2) = (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogY) := pow_two q11EdgeS002G031082P00LogY
  have hBridge8 : (q11EdgeS002G031082P00LogY ^ 2) = N3.frac (6981506395717241448225) (1399647613825373436421921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P00LogH0 = N3.frac (37663028561554137269273089616259297547404211657634305612071661420536206640041148463938082810678114015733656152031874443732) (37600323410230747196493499094885633665948696485603285141612748680946302052295300112899239254623559611692482582392896975207) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P00LogH1 = N3.frac (26944822980548780902754798021071148806395253793561554046829417043667152966578744537255290218531687) (80592407057656597187215145543926042409639547951163563675782218179406036539854525686375933979479701) := rfl
  have hInt19 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (80592407057656597187215145543926042409639547951163563675782218179406036539854525686375933979479701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37600323410230747196493499094885633665948696485603285141612748680946302052295300112899239254623559611692482582392896975207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6981506395717241448225 : Int) * (26944822980548780902754798021071148806395253793561554046829417043667152966578744537255290218531687 : Int) * (37600323410230747196493499094885633665948696485603285141612748680946302052295300112899239254623559611692482582392896975207 : Int) = (62705151323390072779590521373663881455515172031020470458912739589904587745848351038843556054554404041173569638977468525 : Int) * 1399647613825373436421921 * 80592407057656597187215145543926042409639547951163563675782218179406036539854525686375933979479701 := rfl
  have hBridge23 : ((q11EdgeS002G031082P00LogY ^ 2) * q11EdgeS002G031082P00LogH1) = N3.frac (62705151323390072779590521373663881455515172031020470458912739589904587745848351038843556054554404041173569638977468525) (37600323410230747196493499094885633665948696485603285141612748680946302052295300112899239254623559611692482582392896975207) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37600323410230747196493499094885633665948696485603285141612748680946302052295300112899239254623559611692482582392896975207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37600323410230747196493499094885633665948696485603285141612748680946302052295300112899239254623559611692482582392896975207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37600323410230747196493499094885633665948696485603285141612748680946302052295300112899239254623559611692482582392896975207 + (62705151323390072779590521373663881455515172031020470458912739589904587745848351038843556054554404041173569638977468525 : Int) * 1) * (37600323410230747196493499094885633665948696485603285141612748680946302052295300112899239254623559611692482582392896975207 : Int) = (37663028561554137269273089616259297547404211657634305612071661420536206640041148463938082810678114015733656152031874443732 : Int) * 1 * 37600323410230747196493499094885633665948696485603285141612748680946302052295300112899239254623559611692482582392896975207 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G031082P00LogY ^ 2) * q11EdgeS002G031082P00LogH1)) = N3.frac (37663028561554137269273089616259297547404211657634305612071661420536206640041148463938082810678114015733656152031874443732) (37600323410230747196493499094885633665948696485603285141612748680946302052295300112899239254623559611692482582392896975207) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37600323410230747196493499094885633665948696485603285141612748680946302052295300112899239254623559611692482582392896975207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37600323410230747196493499094885633665948696485603285141612748680946302052295300112899239254623559611692482582392896975207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37663028561554137269273089616259297547404211657634305612071661420536206640041148463938082810678114015733656152031874443732 : Int) * 37600323410230747196493499094885633665948696485603285141612748680946302052295300112899239254623559611692482582392896975207 = (37663028561554137269273089616259297547404211657634305612071661420536206640041148463938082810678114015733656152031874443732 : Int) * 37600323410230747196493499094885633665948696485603285141612748680946302052295300112899239254623559611692482582392896975207 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G031082P00LogY ^ 2) * q11EdgeS002G031082P00LogH1)) = q11EdgeS002G031082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P00LogY ^ 2) 0 5 q11EdgeS002G031082P00LogH1 q11EdgeS002G031082P00LogH0 q11EdgeS002G031082P00LogH1_exact hBridge32
theorem q11EdgeS002G031082P00LogP0_exact : (q11EdgeS002G031082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G031082P00LogP0 := by
  have hBridge1 : q11EdgeS002G031082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G031082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G031082P00LogP1_exact : (q11EdgeS002G031082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G031082P00LogP1 := by
  have hBridge1 : q11EdgeS002G031082P00LogP1 = N3.frac (6981506395717241448225) (1399647613825373436421921) := rfl
  have hBridge2 : q11EdgeS002G031082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G031082P00LogY = N3.frac (83555409135) (1183067036911) := rfl
  have hInt4 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83555409135 : Int) * (83555409135 : Int) * (1399647613825373436421921 : Int) = (6981506395717241448225 : Int) * 1183067036911 * 1183067036911 := rfl
  have hBridge8 : (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogY) = N3.frac (6981506395717241448225) (1399647613825373436421921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P00LogY ^ 2) = (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogY) := pow_two q11EdgeS002G031082P00LogY
  have hBridge10 : (q11EdgeS002G031082P00LogY ^ 2) = N3.frac (6981506395717241448225) (1399647613825373436421921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6981506395717241448225 : Int) * (1399647613825373436421921 : Int) = (6981506395717241448225 : Int) * 1 * 1399647613825373436421921 := rfl
  have hBridge15 : (q11EdgeS002G031082P00LogP0 * (q11EdgeS002G031082P00LogY ^ 2)) = N3.frac (6981506395717241448225) (1399647613825373436421921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6981506395717241448225 : Int) * 1399647613825373436421921 = (6981506395717241448225 : Int) * 1399647613825373436421921 := rfl
  have hBridge19 : (q11EdgeS002G031082P00LogP0 * (q11EdgeS002G031082P00LogY ^ 2)) = q11EdgeS002G031082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P00LogY ^ 2) 0 q11EdgeS002G031082P00LogP0 q11EdgeS002G031082P00LogP1 q11EdgeS002G031082P00LogP0_exact hBridge19
theorem q11EdgeS002G031082P00LogP2_exact : (q11EdgeS002G031082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G031082P00LogP2 := by
  have hBridge1 : q11EdgeS002G031082P00LogP2 = N3.frac (48741431553440747540598233092801895355650625) (1959013442887061689924339286600076867159129330241) := rfl
  have hBridge2 : q11EdgeS002G031082P00LogP1 = N3.frac (6981506395717241448225) (1399647613825373436421921) := rfl
  have hBridge3 : q11EdgeS002G031082P00LogY = N3.frac (83555409135) (1183067036911) := rfl
  have hInt4 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83555409135 : Int) * (83555409135 : Int) * (1399647613825373436421921 : Int) = (6981506395717241448225 : Int) * 1183067036911 * 1183067036911 := rfl
  have hBridge8 : (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogY) = N3.frac (6981506395717241448225) (1399647613825373436421921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P00LogY ^ 2) = (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogY) := pow_two q11EdgeS002G031082P00LogY
  have hBridge10 : (q11EdgeS002G031082P00LogY ^ 2) = N3.frac (6981506395717241448225) (1399647613825373436421921) := hBridge9.trans hBridge8
  have hInt11 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1959013442887061689924339286600076867159129330241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6981506395717241448225 : Int) * (6981506395717241448225 : Int) * (1959013442887061689924339286600076867159129330241 : Int) = (48741431553440747540598233092801895355650625 : Int) * 1399647613825373436421921 * 1399647613825373436421921 := rfl
  have hBridge15 : (q11EdgeS002G031082P00LogP1 * (q11EdgeS002G031082P00LogY ^ 2)) = N3.frac (48741431553440747540598233092801895355650625) (1959013442887061689924339286600076867159129330241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1959013442887061689924339286600076867159129330241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1959013442887061689924339286600076867159129330241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48741431553440747540598233092801895355650625 : Int) * 1959013442887061689924339286600076867159129330241 = (48741431553440747540598233092801895355650625 : Int) * 1959013442887061689924339286600076867159129330241 := rfl
  have hBridge19 : (q11EdgeS002G031082P00LogP1 * (q11EdgeS002G031082P00LogY ^ 2)) = q11EdgeS002G031082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P00LogY ^ 2) 1 q11EdgeS002G031082P00LogP1 q11EdgeS002G031082P00LogP2 q11EdgeS002G031082P00LogP1_exact hBridge19
theorem q11EdgeS002G031082P00LogP3_exact : (q11EdgeS002G031082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G031082P00LogP3 := by
  have hBridge1 : q11EdgeS002G031082P00LogP3 = N3.frac (340288616126760738164216639710842344579952990071158630712126390625) (2741928490788705380238780410885090925021254816082941530671039884220612961) := rfl
  have hBridge2 : q11EdgeS002G031082P00LogP2 = N3.frac (48741431553440747540598233092801895355650625) (1959013442887061689924339286600076867159129330241) := rfl
  have hBridge3 : q11EdgeS002G031082P00LogY = N3.frac (83555409135) (1183067036911) := rfl
  have hInt4 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83555409135 : Int) * (83555409135 : Int) * (1399647613825373436421921 : Int) = (6981506395717241448225 : Int) * 1183067036911 * 1183067036911 := rfl
  have hBridge8 : (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogY) = N3.frac (6981506395717241448225) (1399647613825373436421921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P00LogY ^ 2) = (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogY) := pow_two q11EdgeS002G031082P00LogY
  have hBridge10 : (q11EdgeS002G031082P00LogY ^ 2) = N3.frac (6981506395717241448225) (1399647613825373436421921) := hBridge9.trans hBridge8
  have hInt11 : (1959013442887061689924339286600076867159129330241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2741928490788705380238780410885090925021254816082941530671039884220612961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48741431553440747540598233092801895355650625 : Int) * (6981506395717241448225 : Int) * (2741928490788705380238780410885090925021254816082941530671039884220612961 : Int) = (340288616126760738164216639710842344579952990071158630712126390625 : Int) * 1959013442887061689924339286600076867159129330241 * 1399647613825373436421921 := rfl
  have hBridge15 : (q11EdgeS002G031082P00LogP2 * (q11EdgeS002G031082P00LogY ^ 2)) = N3.frac (340288616126760738164216639710842344579952990071158630712126390625) (2741928490788705380238780410885090925021254816082941530671039884220612961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2741928490788705380238780410885090925021254816082941530671039884220612961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2741928490788705380238780410885090925021254816082941530671039884220612961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (340288616126760738164216639710842344579952990071158630712126390625 : Int) * 2741928490788705380238780410885090925021254816082941530671039884220612961 = (340288616126760738164216639710842344579952990071158630712126390625 : Int) * 2741928490788705380238780410885090925021254816082941530671039884220612961 := rfl
  have hBridge19 : (q11EdgeS002G031082P00LogP2 * (q11EdgeS002G031082P00LogY ^ 2)) = q11EdgeS002G031082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P00LogY ^ 2) 2 q11EdgeS002G031082P00LogP2 q11EdgeS002G031082P00LogP3 q11EdgeS002G031082P00LogP2_exact hBridge19
theorem q11EdgeS002G031082P00LogP4_exact : (q11EdgeS002G031082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G031082P00LogP4 := by
  have hBridge1 : q11EdgeS002G031082P00LogP4 = N3.frac (2375727149878749323973637992325629550060582997442345447277210662292379042356117062890625) (3837733669412218913676911692567906781411407045293503032180105627590763644754977413636949237118081) := rfl
  have hBridge2 : q11EdgeS002G031082P00LogP3 = N3.frac (340288616126760738164216639710842344579952990071158630712126390625) (2741928490788705380238780410885090925021254816082941530671039884220612961) := rfl
  have hBridge3 : q11EdgeS002G031082P00LogY = N3.frac (83555409135) (1183067036911) := rfl
  have hInt4 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83555409135 : Int) * (83555409135 : Int) * (1399647613825373436421921 : Int) = (6981506395717241448225 : Int) * 1183067036911 * 1183067036911 := rfl
  have hBridge8 : (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogY) = N3.frac (6981506395717241448225) (1399647613825373436421921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P00LogY ^ 2) = (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogY) := pow_two q11EdgeS002G031082P00LogY
  have hBridge10 : (q11EdgeS002G031082P00LogY ^ 2) = N3.frac (6981506395717241448225) (1399647613825373436421921) := hBridge9.trans hBridge8
  have hInt11 : (2741928490788705380238780410885090925021254816082941530671039884220612961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3837733669412218913676911692567906781411407045293503032180105627590763644754977413636949237118081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (340288616126760738164216639710842344579952990071158630712126390625 : Int) * (6981506395717241448225 : Int) * (3837733669412218913676911692567906781411407045293503032180105627590763644754977413636949237118081 : Int) = (2375727149878749323973637992325629550060582997442345447277210662292379042356117062890625 : Int) * 2741928490788705380238780410885090925021254816082941530671039884220612961 * 1399647613825373436421921 := rfl
  have hBridge15 : (q11EdgeS002G031082P00LogP3 * (q11EdgeS002G031082P00LogY ^ 2)) = N3.frac (2375727149878749323973637992325629550060582997442345447277210662292379042356117062890625) (3837733669412218913676911692567906781411407045293503032180105627590763644754977413636949237118081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3837733669412218913676911692567906781411407045293503032180105627590763644754977413636949237118081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3837733669412218913676911692567906781411407045293503032180105627590763644754977413636949237118081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2375727149878749323973637992325629550060582997442345447277210662292379042356117062890625 : Int) * 3837733669412218913676911692567906781411407045293503032180105627590763644754977413636949237118081 = (2375727149878749323973637992325629550060582997442345447277210662292379042356117062890625 : Int) * 3837733669412218913676911692567906781411407045293503032180105627590763644754977413636949237118081 := rfl
  have hBridge19 : (q11EdgeS002G031082P00LogP3 * (q11EdgeS002G031082P00LogY ^ 2)) = q11EdgeS002G031082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P00LogY ^ 2) 3 q11EdgeS002G031082P00LogP3 q11EdgeS002G031082P00LogP4 q11EdgeS002G031082P00LogP3_exact hBridge19
theorem q11EdgeS002G031082P00LogP5_exact : (q11EdgeS002G031082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G031082P00LogP5 := by
  have hBridge1 : q11EdgeS002G031082P00LogP5 = N3.frac (16586154291357581861490366253114935451486448808342311069538340896102271602434204484659655641422180279775390625) (5371474772890106742356214156412233380849813783657612163087535525849471721756471444699891322089079944527497511770413853601) := rfl
  have hBridge2 : q11EdgeS002G031082P00LogP4 = N3.frac (2375727149878749323973637992325629550060582997442345447277210662292379042356117062890625) (3837733669412218913676911692567906781411407045293503032180105627590763644754977413636949237118081) := rfl
  have hBridge3 : q11EdgeS002G031082P00LogY = N3.frac (83555409135) (1183067036911) := rfl
  have hInt4 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83555409135 : Int) * (83555409135 : Int) * (1399647613825373436421921 : Int) = (6981506395717241448225 : Int) * 1183067036911 * 1183067036911 := rfl
  have hBridge8 : (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogY) = N3.frac (6981506395717241448225) (1399647613825373436421921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P00LogY ^ 2) = (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogY) := pow_two q11EdgeS002G031082P00LogY
  have hBridge10 : (q11EdgeS002G031082P00LogY ^ 2) = N3.frac (6981506395717241448225) (1399647613825373436421921) := hBridge9.trans hBridge8
  have hInt11 : (3837733669412218913676911692567906781411407045293503032180105627590763644754977413636949237118081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5371474772890106742356214156412233380849813783657612163087535525849471721756471444699891322089079944527497511770413853601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2375727149878749323973637992325629550060582997442345447277210662292379042356117062890625 : Int) * (6981506395717241448225 : Int) * (5371474772890106742356214156412233380849813783657612163087535525849471721756471444699891322089079944527497511770413853601 : Int) = (16586154291357581861490366253114935451486448808342311069538340896102271602434204484659655641422180279775390625 : Int) * 3837733669412218913676911692567906781411407045293503032180105627590763644754977413636949237118081 * 1399647613825373436421921 := rfl
  have hBridge15 : (q11EdgeS002G031082P00LogP4 * (q11EdgeS002G031082P00LogY ^ 2)) = N3.frac (16586154291357581861490366253114935451486448808342311069538340896102271602434204484659655641422180279775390625) (5371474772890106742356214156412233380849813783657612163087535525849471721756471444699891322089079944527497511770413853601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5371474772890106742356214156412233380849813783657612163087535525849471721756471444699891322089079944527497511770413853601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5371474772890106742356214156412233380849813783657612163087535525849471721756471444699891322089079944527497511770413853601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16586154291357581861490366253114935451486448808342311069538340896102271602434204484659655641422180279775390625 : Int) * 5371474772890106742356214156412233380849813783657612163087535525849471721756471444699891322089079944527497511770413853601 = (16586154291357581861490366253114935451486448808342311069538340896102271602434204484659655641422180279775390625 : Int) * 5371474772890106742356214156412233380849813783657612163087535525849471721756471444699891322089079944527497511770413853601 := rfl
  have hBridge19 : (q11EdgeS002G031082P00LogP4 * (q11EdgeS002G031082P00LogY ^ 2)) = q11EdgeS002G031082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P00LogY ^ 2) 4 q11EdgeS002G031082P00LogP4 q11EdgeS002G031082P00LogP5 q11EdgeS002G031082P00LogP4_exact hBridge19
theorem q11EdgeS002G031082P00LogP6_exact : (q11EdgeS002G031082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G031082P00LogP6 := by
  have hBridge1 : q11EdgeS002G031082P00LogP6 = N3.frac (115796342265465928322147606842683452172834677831883508853318981316887168072905433718231265518939859726578214694563683724590087890625) (7518171848598827605208046199737073036576844504864388596204414088825467839871946795249774140184440395482553763613395871261154307565343126561187521) := rfl
  have hBridge2 : q11EdgeS002G031082P00LogP5 = N3.frac (16586154291357581861490366253114935451486448808342311069538340896102271602434204484659655641422180279775390625) (5371474772890106742356214156412233380849813783657612163087535525849471721756471444699891322089079944527497511770413853601) := rfl
  have hBridge3 : q11EdgeS002G031082P00LogY = N3.frac (83555409135) (1183067036911) := rfl
  have hInt4 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83555409135 : Int) * (83555409135 : Int) * (1399647613825373436421921 : Int) = (6981506395717241448225 : Int) * 1183067036911 * 1183067036911 := rfl
  have hBridge8 : (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogY) = N3.frac (6981506395717241448225) (1399647613825373436421921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P00LogY ^ 2) = (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogY) := pow_two q11EdgeS002G031082P00LogY
  have hBridge10 : (q11EdgeS002G031082P00LogY ^ 2) = N3.frac (6981506395717241448225) (1399647613825373436421921) := hBridge9.trans hBridge8
  have hInt11 : (5371474772890106742356214156412233380849813783657612163087535525849471721756471444699891322089079944527497511770413853601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7518171848598827605208046199737073036576844504864388596204414088825467839871946795249774140184440395482553763613395871261154307565343126561187521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16586154291357581861490366253114935451486448808342311069538340896102271602434204484659655641422180279775390625 : Int) * (6981506395717241448225 : Int) * (7518171848598827605208046199737073036576844504864388596204414088825467839871946795249774140184440395482553763613395871261154307565343126561187521 : Int) = (115796342265465928322147606842683452172834677831883508853318981316887168072905433718231265518939859726578214694563683724590087890625 : Int) * 5371474772890106742356214156412233380849813783657612163087535525849471721756471444699891322089079944527497511770413853601 * 1399647613825373436421921 := rfl
  have hBridge15 : (q11EdgeS002G031082P00LogP5 * (q11EdgeS002G031082P00LogY ^ 2)) = N3.frac (115796342265465928322147606842683452172834677831883508853318981316887168072905433718231265518939859726578214694563683724590087890625) (7518171848598827605208046199737073036576844504864388596204414088825467839871946795249774140184440395482553763613395871261154307565343126561187521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7518171848598827605208046199737073036576844504864388596204414088825467839871946795249774140184440395482553763613395871261154307565343126561187521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7518171848598827605208046199737073036576844504864388596204414088825467839871946795249774140184440395482553763613395871261154307565343126561187521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (115796342265465928322147606842683452172834677831883508853318981316887168072905433718231265518939859726578214694563683724590087890625 : Int) * 7518171848598827605208046199737073036576844504864388596204414088825467839871946795249774140184440395482553763613395871261154307565343126561187521 = (115796342265465928322147606842683452172834677831883508853318981316887168072905433718231265518939859726578214694563683724590087890625 : Int) * 7518171848598827605208046199737073036576844504864388596204414088825467839871946795249774140184440395482553763613395871261154307565343126561187521 := rfl
  have hBridge19 : (q11EdgeS002G031082P00LogP5 * (q11EdgeS002G031082P00LogY ^ 2)) = q11EdgeS002G031082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P00LogY ^ 2) 5 q11EdgeS002G031082P00LogP5 q11EdgeS002G031082P00LogP6 q11EdgeS002G031082P00LogP5_exact hBridge19
def q11EdgeS002G031082P00LogPositive : QI := ⟨((1679814206845 : Rat) / 1099511627776), ((1679814206847 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G031082P00LogPositive_exact : logPos q11EdgeS002G031082P00LogArgument q11EdgeS002G031082P00LogK = q11EdgeS002G031082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G031082P00LogArgument q11EdgeS002G031082P00LogK q11EdgeS002G031082P00LogDown q11EdgeS002G031082P00LogUp q11EdgeS002G031082P00LogY q11EdgeS002G031082P00LogH0 q11EdgeS002G031082P00LogP6 q11EdgeS002G031082P00LogPositive
    q11EdgeS002G031082P00LogDown_exact q11EdgeS002G031082P00LogUp_exact q11EdgeS002G031082P00LogY_exact q11EdgeS002G031082P00LogH0_exact q11EdgeS002G031082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P00LogDown = N3.frac (633311223023) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G031082P00LogUp = N3.frac (1266622446047) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G031082P00LogY = N3.frac (83555409135) (1183067036911) := rfl
  have hBridge7 : q11EdgeS002G031082P00LogH0 = N3.frac (37663028561554137269273089616259297547404211657634305612071661420536206640041148463938082810678114015733656152031874443732) (37600323410230747196493499094885633665948696485603285141612748680946302052295300112899239254623559611692482582392896975207) := rfl
  have hBridge8 : q11EdgeS002G031082P00LogP6 = N3.frac (115796342265465928322147606842683452172834677831883508853318981316887168072905433718231265518939859726578214694563683724590087890625) (7518171848598827605208046199737073036576844504864388596204414088825467839871946795249774140184440395482553763613395871261154307565343126561187521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (633311223023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 633311223022 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G031082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1183067036911 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1183067036910 rfl
  have hInt15 : (0 : Int) * 1183067036911 ≤ (83555409135 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83555409135 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G031082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37600323410230747196493499094885633665948696485603285141612748680946302052295300112899239254623559611692482582392896975207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (44483703203836996788541084263460607055596550748965557722735227605789265292511798870939186754473550926536399118485042044471440120865577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83555409135 : Int) * (37663028561554137269273089616259297547404211657634305612071661420536206640041148463938082810678114015733656152031874443732 : Int) * (44483703203836996788541084263460607055596550748965557722735227605789265292511798870939186754473550926536399118485042044471440120865577 : Int) = (3146949760723846470986064666932065754821060962275770951628274264932098036889541833139623302553720563374803466972433030706977796291820 : Int) * 1183067036911 * 37600323410230747196493499094885633665948696485603285141612748680946302052295300112899239254623559611692482582392896975207 := rfl
  have hBridge21 : (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogH0) = N3.frac (3146949760723846470986064666932065754821060962275770951628274264932098036889541833139623302553720563374803466972433030706977796291820) (44483703203836996788541084263460607055596550748965557722735227605789265292511798870939186754473550926536399118485042044471440120865577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (44483703203836996788541084263460607055596550748965557722735227605789265292511798870939186754473550926536399118485042044471440120865577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (44483703203836996788541084263460607055596550748965557722735227605789265292511798870939186754473550926536399118485042044471440120865577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3146949760723846470986064666932065754821060962275770951628274264932098036889541833139623302553720563374803466972433030706977796291820 : Int) * (44483703203836996788541084263460607055596550748965557722735227605789265292511798870939186754473550926536399118485042044471440120865577 : Int) = (6293899521447692941972129333864131509642121924551541903256548529864196073779083666279246605107441126749606933944866061413955592583640 : Int) * 1 * 44483703203836996788541084263460607055596550748965557722735227605789265292511798870939186754473550926536399118485042044471440120865577 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogH0)) = N3.frac (6293899521447692941972129333864131509642121924551541903256548529864196073779083666279246605107441126749606933944866061413955592583640) (44483703203836996788541084263460607055596550748965557722735227605789265292511798870939186754473550926536399118485042044471440120865577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7518171848598827605208046199737073036576844504864388596204414088825467839871946795249774140184440395482553763613395871261154307565343126561187521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8894501291909510282041993329218533064658960550924305142395215037325608193550627916729192702169998633710237871113351381959375047308874443255744581406899587631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83555409135 : Int) * (115796342265465928322147606842683452172834677831883508853318981316887168072905433718231265518939859726578214694563683724590087890625 : Int) * (8894501291909510282041993329218533064658960550924305142395215037325608193550627916729192702169998633710237871113351381959375047308874443255744581406899587631 : Int) = (9675410754327498422359627371601541427595406238958941329898462186593928412963123022491437698983838070913751962382137653920865453866781005859375 : Int) * 1183067036911 * 7518171848598827605208046199737073036576844504864388596204414088825467839871946795249774140184440395482553763613395871261154307565343126561187521 := rfl
  have hBridge31 : (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogP6) = N3.frac (9675410754327498422359627371601541427595406238958941329898462186593928412963123022491437698983838070913751962382137653920865453866781005859375) (8894501291909510282041993329218533064658960550924305142395215037325608193550627916729192702169998633710237871113351381959375047308874443255744581406899587631) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1183067036911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (83555409135 : Int) * (83555409135 : Int) * (1399647613825373436421921 : Int) = (6981506395717241448225 : Int) * 1183067036911 * 1183067036911 := rfl
  have hBridge36 : (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogY) = N3.frac (6981506395717241448225) (1399647613825373436421921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G031082P00LogY ^ 2) = (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogY) := pow_two q11EdgeS002G031082P00LogY
  have hBridge38 : (q11EdgeS002G031082P00LogY ^ 2) = N3.frac (6981506395717241448225) (1399647613825373436421921) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1399647613825373436421921 - (6981506395717241448225 : Int) * 1) * (1399647613825373436421921 : Int) = (1392666107429656194973696 : Int) * 1 * 1399647613825373436421921 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G031082P00LogY ^ 2)) = N3.frac (1392666107429656194973696) (1399647613825373436421921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (8894501291909510282041993329218533064658960550924305142395215037325608193550627916729192702169998633710237871113351381959375047308874443255744581406899587631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1399647613825373436421921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8850135112134828062424118306010099925465922596231642456105712123973708516076595922234481901762491671878001529283353818926197896091351684780343737051466694656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1392666107429656194973696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (9675410754327498422359627371601541427595406238958941329898462186593928412963123022491437698983838070913751962382137653920865453866781005859375 : Int) * 1399647613825373436421921 * (8850135112134828062424118306010099925465922596231642456105712123973708516076595922234481901762491671878001529283353818926197896091351684780343737051466694656 : Int) = (9675410754327498422359627371601541427595406238958941329898462186593928412963123022491437698983838070913751962382137653920865453866781005859375 : Int) * 8894501291909510282041993329218533064658960550924305142395215037325608193550627916729192702169998633710237871113351381959375047308874443255744581406899587631 * (1392666107429656194973696 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogP6) / ((1 : Rat) - (q11EdgeS002G031082P00LogY ^ 2))) = N3.frac (9675410754327498422359627371601541427595406238958941329898462186593928412963123022491437698983838070913751962382137653920865453866781005859375) (8850135112134828062424118306010099925465922596231642456105712123973708516076595922234481901762491671878001529283353818926197896091351684780343737051466694656) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8850135112134828062424118306010099925465922596231642456105712123973708516076595922234481901762491671878001529283353818926197896091351684780343737051466694656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4425067556067414031212059153005049962732961298115821228052856061986854258038297961117240950881245835939000764641676909463098948045675842390171868525733347328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (9675410754327498422359627371601541427595406238958941329898462186593928412963123022491437698983838070913751962382137653920865453866781005859375 : Int) * (4425067556067414031212059153005049962732961298115821228052856061986854258038297961117240950881245835939000764641676909463098948045675842390171868525733347328 : Int) = (9675410754327498422359627371601541427595406238958941329898462186593928412963123022491437698983838070913751962382137653920865453866781005859375 : Int) * 1 * 8850135112134828062424118306010099925465922596231642456105712123973708516076595922234481901762491671878001529283353818926197896091351684780343737051466694656 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogP6) / ((1 : Rat) - (q11EdgeS002G031082P00LogY ^ 2)))) = N3.frac (9675410754327498422359627371601541427595406238958941329898462186593928412963123022491437698983838070913751962382137653920865453866781005859375) (4425067556067414031212059153005049962732961298115821228052856061986854258038297961117240950881245835939000764641676909463098948045675842390171868525733347328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G031082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G031082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G031082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G031082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1266622446047 : Int) * 549755813888 - (633311223023 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G031082P00LogUp - q11EdgeS002G031082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1266622446046 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (633311223023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1266622446046 : Int) = (1 : Int) * 1099511627776 * (633311223023 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G031082P00LogUp - q11EdgeS002G031082P00LogDown) / q11EdgeS002G031082P00LogDown) = N3.frac (1) (1266622446046) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (44483703203836996788541084263460607055596550748965557722735227605789265292511798870939186754473550926536399118485042044471440120865577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4425067556067414031212059153005049962732961298115821228052856061986854258038297961117240950881245835939000764641676909463098948045675842390171868525733347328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (30975472892471898218484414071035349739130729086810748596369992433907979806268085727820686656168720851573005352491738366241692636319730896731203079680133431296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((6293899521447692941972129333864131509642121924551541903256548529864196073779083666279246605107441126749606933944866061413955592583640 : Int) * 4425067556067414031212059153005049962732961298115821228052856061986854258038297961117240950881245835939000764641676909463098948045675842390171868525733347328 - (9675410754327498422359627371601541427595406238958941329898462186593928412963123022491437698983838070913751962382137653920865453866781005859375 : Int) * 44483703203836996788541084263460607055596550748965557722735227605789265292511798870939186754473550926536399118485042044471440120865577) * (30975472892471898218484414071035349739130729086810748596369992433907979806268085727820686656168720851573005352491738366241692636319730896731203079680133431296 : Int) = (4382650273543899498904561792439545516088218491859517525083794419298393799117511505905468302910568678826802148374606339722334465804225910751075079404198951095 : Int) * 44483703203836996788541084263460607055596550748965557722735227605789265292511798870939186754473550926536399118485042044471440120865577 * 4425067556067414031212059153005049962732961298115821228052856061986854258038297961117240950881245835939000764641676909463098948045675842390171868525733347328 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogP6) / ((1 : Rat) - (q11EdgeS002G031082P00LogY ^ 2))))) = N3.frac (4382650273543899498904561792439545516088218491859517525083794419298393799117511505905468302910568678826802148374606339722334465804225910751075079404198951095) (30975472892471898218484414071035349739130729086810748596369992433907979806268085727820686656168720851573005352491738366241692636319730896731203079680133431296) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G031082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (30975472892471898218484414071035349739130729086810748596369992433907979806268085727820686656168720851573005352491738366241692636319730896731203079680133431296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (14770256468044232472650725398557352895322193663983701990303989617303838637479822982702582672199592996393683124776715453263136213455071876874543704834048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4382650273543899498904561792439545516088218491859517525083794419298393799117511505905468302910568678826802148374606339722334465804225910751075079404198951095 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 30975472892471898218484414071035349739130729086810748596369992433907979806268085727820686656168720851573005352491738366241692636319730896731203079680133431296) * (14770256468044232472650725398557352895322193663983701990303989617303838637479822982702582672199592996393683124776715453263136213455071876874543704834048000000000000000000000 : Int) = (22565733755779132825808381463467437187036654749888392140323412111615794504345873236003934509047602497740007197745326809868800424208941131070618001462962768367959751944431907 : Int) * 30975472892471898218484414071035349739130729086810748596369992433907979806268085727820686656168720851573005352491738366241692636319730896731203079680133431296 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogP6) / ((1 : Rat) - (q11EdgeS002G031082P00LogY ^ 2))))) + ((q11EdgeS002G031082P00LogK : Rat) * L2.lo)) = N3.frac (22565733755779132825808381463467437187036654749888392140323412111615794504345873236003934509047602497740007197745326809868800424208941131070618001462962768367959751944431907) (14770256468044232472650725398557352895322193663983701990303989617303838637479822982702582672199592996393683124776715453263136213455071876874543704834048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (44483703203836996788541084263460607055596550748965557722735227605789265292511798870939186754473550926536399118485042044471440120865577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4425067556067414031212059153005049962732961298115821228052856061986854258038297961117240950881245835939000764641676909463098948045675842390171868525733347328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (30975472892471898218484414071035349739130729086810748596369992433907979806268085727820686656168720851573005352491738366241692636319730896731203079680133431296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((6293899521447692941972129333864131509642121924551541903256548529864196073779083666279246605107441126749606933944866061413955592583640 : Int) * 4425067556067414031212059153005049962732961298115821228052856061986854258038297961117240950881245835939000764641676909463098948045675842390171868525733347328 + (9675410754327498422359627371601541427595406238958941329898462186593928412963123022491437698983838070913751962382137653920865453866781005859375 : Int) * 44483703203836996788541084263460607055596550748965557722735227605789265292511798870939186754473550926536399118485042044471440120865577) * (30975472892471898218484414071035349739130729086810748596369992433907979806268085727820686656168720851573005352491738366241692636319730896731203079680133431296 : Int) = (4382650273544034954655122377417458550871420913439503860771139844477012377588123820903249786632883558954587922107599132249807815731380802867429214338280982345 : Int) * 44483703203836996788541084263460607055596550748965557722735227605789265292511798870939186754473550926536399118485042044471440120865577 * 4425067556067414031212059153005049962732961298115821228052856061986854258038297961117240950881245835939000764641676909463098948045675842390171868525733347328 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogP6) / ((1 : Rat) - (q11EdgeS002G031082P00LogY ^ 2))))) = N3.frac (4382650273544034954655122377417458550871420913439503860771139844477012377588123820903249786632883558954587922107599132249807815731380802867429214338280982345) (30975472892471898218484414071035349739130729086810748596369992433907979806268085727820686656168720851573005352491738366241692636319730896731203079680133431296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (30975472892471898218484414071035349739130729086810748596369992433907979806268085727820686656168720851573005352491738366241692636319730896731203079680133431296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1266622446046 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (30975472892471898218484414071035349739130729086810748596369992433907979806268085727820686656168720851573005352491738366241692636319730896731203079680133431296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4382650273544034954655122377417458550871420913439503860771139844477012377588123820903249786632883558954587922107599132249807815731380802867429214338280982345 : Int) * 1266622446046 + (1 : Int) * 30975472892471898218484414071035349739130729086810748596369992433907979806268085727820686656168720851573005352491738366241692636319730896731203079680133431296) * (30975472892471898218484414071035349739130729086810748596369992433907979806268085727820686656168720851573005352491738366241692636319730896731203079680133431296 : Int) = (4382650273568490129114700018751428596882805688490779897793502900636954526482073424064748161013019691039746358322186566844047365766093098921847126712958715721 : Int) * 30975472892471898218484414071035349739130729086810748596369992433907979806268085727820686656168720851573005352491738366241692636319730896731203079680133431296 * 1266622446046 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogP6) / ((1 : Rat) - (q11EdgeS002G031082P00LogY ^ 2))))) + ((q11EdgeS002G031082P00LogUp - q11EdgeS002G031082P00LogDown) / q11EdgeS002G031082P00LogDown)) = N3.frac (4382650273568490129114700018751428596882805688490779897793502900636954526482073424064748161013019691039746358322186566844047365766093098921847126712958715721) (30975472892471898218484414071035349739130729086810748596369992433907979806268085727820686656168720851573005352491738366241692636319730896731203079680133431296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G031082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (30975472892471898218484414071035349739130729086810748596369992433907979806268085727820686656168720851573005352491738366241692636319730896731203079680133431296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (14770256468044232472650725398557352895322193663983701990303989617303838637479822982702582672199592996393683124776715453263136213455071876874543704834048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4382650273568490129114700018751428596882805688490779897793502900636954526482073424064748161013019691039746358322186566844047365766093098921847126712958715721 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 30975472892471898218484414071035349739130729086810748596369992433907979806268085727820686656168720851573005352491738366241692636319730896731203079680133431296) * (14770256468044232472650725398557352895322193663983701990303989617303838637479822982702582672199592996393683124776715453263136213455071876874543704834048000000000000000000000 : Int) = (22565733755790858552065748202786679129075932792096745694185015819650396776645306897954568424812881878380316332829439772984902123402347553162700708191611538900311439451756253 : Int) * 30975472892471898218484414071035349739130729086810748596369992433907979806268085727820686656168720851573005352491738366241692636319730896731203079680133431296 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogP6) / ((1 : Rat) - (q11EdgeS002G031082P00LogY ^ 2))))) + ((q11EdgeS002G031082P00LogUp - q11EdgeS002G031082P00LogDown) / q11EdgeS002G031082P00LogDown)) + ((q11EdgeS002G031082P00LogK : Rat) * L2.hi)) = N3.frac (22565733755790858552065748202786679129075932792096745694185015819650396776645306897954568424812881878380316332829439772984902123402347553162700708191611538900311439451756253) (14770256468044232472650725398557352895322193663983701990303989617303838637479822982702582672199592996393683124776715453263136213455071876874543704834048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (14770256468044232472650725398557352895322193663983701990303989617303838637479822982702582672199592996393683124776715453263136213455071876874543704834048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1679814206845 : Int) * 14770256468044232472650725398557352895322193663983701990303989617303838637479822982702582672199592996393683124776715453263136213455071876874543704834048000000000000000000000 ≤ (22565733755779132825808381463467437187036654749888392140323412111615794504345873236003934509047602497740007197745326809868800424208941131070618001462962768367959751944431907 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11590921015716725869510677591291769437241394685055258494792824792811854447297575549428880991446911615861160968468189936223998262336637287736009353280109784475507165161848832 rfl
  have hInt114 : (22565733755779132825808381463467437187036654749888392140323412111615794504345873236003934509047602497740007197745326809868800424208941131070618001462962768367959751944431907 : Int) * 1099511627776 < ((1679814206845 : Int)+1) * 14770256468044232472650725398557352895322193663983701990303989617303838637479822982702582672199592996393683124776715453263136213455071876874543704834048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3179335452327506603140047807265583458080798978928443495511164824491984190182247433273701680752681380532522156308525517039137951118434589138534351553938215524492834838151167 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogP6) / ((1 : Rat) - (q11EdgeS002G031082P00LogY ^ 2))))) + ((q11EdgeS002G031082P00LogK : Rat) * L2.lo))) = N3.frac (1679814206845) 1099511627776 := root129_rdn_cert (1679814206845 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (14770256468044232472650725398557352895322193663983701990303989617303838637479822982702582672199592996393683124776715453263136213455071876874543704834048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1679814206847 : Int)-1) * 14770256468044232472650725398557352895322193663983701990303989617303838637479822982702582672199592996393683124776715453263136213455071876874543704834048000000000000000000000 < (22565733755790858552065748202786679129075932792096745694185015819650396776645306897954568424812881878380316332829439772984902123402347553162700708191611538900311439451756253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9713236911765581257161122002712461658280450772357940151451829324206715944087764644881498870482716895643192596539103038662663449679549648098103269453167784954182758016483327 rfl
  have hInt118 : (22565733755790858552065748202786679129075932792096745694185015819650396776645306897954568424812881878380316332829439772984902123402347553162700708191611538900311439451756253 : Int) * 1099511627776 ≤ (1679814206847 : Int) * 14770256468044232472650725398557352895322193663983701990303989617303838637479822982702582672199592996393683124776715453263136213455071876874543704834048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5057019556278651215489603395844891237041742891625761838852160293097122693392058337821083801716876100750490528237612414600472763775522228776440435380880215045817241983516672 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogP6) / ((1 : Rat) - (q11EdgeS002G031082P00LogY ^ 2))))) + ((q11EdgeS002G031082P00LogUp - q11EdgeS002G031082P00LogDown) / q11EdgeS002G031082P00LogDown)) + ((q11EdgeS002G031082P00LogK : Rat) * L2.hi))) = N3.frac (1679814206847) 1099511627776 := root129_rup_cert (1679814206847 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G031082P00LogPositive.lo = N3.frac (1679814206845) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G031082P00LogPositive.hi = N3.frac (1679814206847) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1679814206845 : Int) * 1099511627776 = (1679814206845 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogP6) / ((1 : Rat) - (q11EdgeS002G031082P00LogY ^ 2))))) + ((q11EdgeS002G031082P00LogK : Rat) * L2.lo))) = q11EdgeS002G031082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1679814206847 : Int) * 1099511627776 = (1679814206847 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G031082P00LogY * q11EdgeS002G031082P00LogP6) / ((1 : Rat) - (q11EdgeS002G031082P00LogY ^ 2))))) + ((q11EdgeS002G031082P00LogUp - q11EdgeS002G031082P00LogDown) / q11EdgeS002G031082P00LogDown)) + ((q11EdgeS002G031082P00LogK : Rat) * L2.hi))) = q11EdgeS002G031082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G031082P00LogValue : QI := ⟨((1679814206845 : Rat) / 1099511627776), ((1679814206847 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G031082P00LogValue_exact : logI q11EdgeS002G031082P00LogArgument = q11EdgeS002G031082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G031082P00LogArgument q11EdgeS002G031082P00LogK q11EdgeS002G031082P00LogPositive q11EdgeS002G031082P00LogValue q11EdgeS002G031082P00LogK_exact q11EdgeS002G031082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P00LogArgument = N3.frac (299259237934889512729093527686705134161) (64944177496557835733102512254025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64944177496557835733102512254025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64944177496557835733102512254024999999 rfl
  have hInt7 : (0 : Int) * 64944177496557835733102512254025000000 < (299259237934889512729093527686705134161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299259237934889512729093527686705134160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G031082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G031082P00LogPositive.lo = N3.frac (1679814206845) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G031082P00LogPositive.hi = N3.frac (1679814206847) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G031082P00LogValue.lo = N3.frac (1679814206845) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G031082P00LogValue.hi = N3.frac (1679814206847) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1679814206845 : Int) * 1099511627776 = (1679814206845 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G031082P00LogPositive.lo = q11EdgeS002G031082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1679814206847 : Int) * 1099511627776 = (1679814206847 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G031082P00LogPositive.hi = q11EdgeS002G031082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G031082P00AtanMagnitude : Rat := ((5742556741665413373 : Rat) / 523515526000000000)
def q11EdgeS002G031082P00AtanReduced : Rat := ((523515526000000000 : Rat) / 5742556741665413373)
def q11EdgeS002G031082P00AtanRatio : Rat := ((523515526000000000 : Rat) / 5742556741665413373)
def q11EdgeS002G031082P00AtanDown : Rat := ((12529510679 : Rat) / 137438953472)
def q11EdgeS002G031082P00AtanUp : Rat := ((100236085433 : Rat) / 1099511627776)
def q11EdgeS002G031082P00AtanIndex : Nat := 0
theorem q11EdgeS002G031082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G031082P00AtanArgument = q11EdgeS002G031082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G031082P00AtanArgument = N3.frac (5742556741665413373) (523515526000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (523515526000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523515525999999999 rfl
  have hInt5 : (0 : Int) * 523515526000000000 ≤ (5742556741665413373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5742556741665413373 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G031082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G031082P00AtanMagnitude = N3.frac (5742556741665413373) (523515526000000000) := rfl
  have hInt8 : (523515526000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (523515526000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5742556741665413373 : Int) * 523515526000000000 = (5742556741665413373 : Int) * 523515526000000000 := rfl
  have hBridge11 : q11EdgeS002G031082P00AtanArgument = q11EdgeS002G031082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G031082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G031082P00AtanMagnitude = q11EdgeS002G031082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G031082P00AtanMagnitude = N3.frac (5742556741665413373) (523515526000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (523515526000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523515525999999999 rfl
  have hInt5 : (1 : Int) * 523515526000000000 < (5742556741665413373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5219041215665413372 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G031082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (523515526000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5742556741665413373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5742556741665413373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 523515526000000000 * (5742556741665413373 : Int) = (523515526000000000 : Int) * 1 * (5742556741665413373 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G031082P00AtanMagnitude) = N3.frac (523515526000000000) (5742556741665413373) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G031082P00AtanReduced = N3.frac (523515526000000000) (5742556741665413373) := rfl
  have hInt14 : (5742556741665413373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5742556741665413373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (523515526000000000 : Int) * 5742556741665413373 = (523515526000000000 : Int) * 5742556741665413373 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G031082P00AtanMagnitude) = q11EdgeS002G031082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G031082P00AtanIndex_exact : atIdx q11EdgeS002G031082P00AtanReduced = q11EdgeS002G031082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G031082P00AtanReduced = N3.frac (523515526000000000) (5742556741665413373) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5742556741665413373 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5742556741665413372 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (523515526000000000 : Int) * 8 < (1 : Int) * 5742556741665413373 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1554432533665413372 rfl
  have hBridge13 : q11EdgeS002G031082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G031082P00AtanIndex]
theorem q11EdgeS002G031082P00AtanRatio_exact : (q11EdgeS002G031082P00AtanReduced - (q11EdgeS002G031082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G031082P00AtanReduced * ((q11EdgeS002G031082P00AtanIndex : Rat) / 4)) = q11EdgeS002G031082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G031082P00AtanReduced = N3.frac (523515526000000000) (5742556741665413373) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G031082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G031082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G031082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G031082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5742556741665413373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5742556741665413373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((523515526000000000 : Int) * 1 - (0 : Int) * 5742556741665413373) * (5742556741665413373 : Int) = (523515526000000000 : Int) * 5742556741665413373 * 1 := rfl
  have hBridge16 : (q11EdgeS002G031082P00AtanReduced - ((q11EdgeS002G031082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (523515526000000000) (5742556741665413373) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5742556741665413373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (523515526000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5742556741665413373 * 1 := rfl
  have hBridge22 : (q11EdgeS002G031082P00AtanReduced * ((q11EdgeS002G031082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G031082P00AtanReduced * ((q11EdgeS002G031082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5742556741665413373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5742556741665413373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (523515526000000000 : Int) * 1 * (5742556741665413373 : Int) = (523515526000000000 : Int) * 5742556741665413373 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G031082P00AtanReduced - ((q11EdgeS002G031082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G031082P00AtanReduced * ((q11EdgeS002G031082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (523515526000000000) (5742556741665413373) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G031082P00AtanRatio = N3.frac (523515526000000000) (5742556741665413373) := rfl
  have hInt35 : (5742556741665413373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5742556741665413373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (523515526000000000 : Int) * 5742556741665413373 = (523515526000000000 : Int) * 5742556741665413373 := rfl
  have hBridge38 : ((q11EdgeS002G031082P00AtanReduced - ((q11EdgeS002G031082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G031082P00AtanReduced * ((q11EdgeS002G031082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G031082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G031082P00AtanDown_exact : rdn q11EdgeS002G031082P00AtanRatio = q11EdgeS002G031082P00AtanDown := by
  have hBridge1 : q11EdgeS002G031082P00AtanRatio = N3.frac (523515526000000000) (5742556741665413373) := rfl
  have hInt2 : 0 < (5742556741665413373 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (100236085432 : Int) * 5742556741665413373 ≤ (523515526000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2586921360376717864 rfl
  have hInt4 : (523515526000000000 : Int) * 1099511627776 < ((100236085432 : Int)+1) * 5742556741665413373 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3155635381288695508 rfl
  have hBridge5 : (rdn q11EdgeS002G031082P00AtanRatio) = N3.frac (100236085432) 1099511627776 := root129_rdn_cert (100236085432 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G031082P00AtanDown = N3.frac (12529510679) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (100236085432 : Int) * 137438953472 = (12529510679 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G031082P00AtanRatio) = q11EdgeS002G031082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G031082P00AtanUp_exact : rup q11EdgeS002G031082P00AtanRatio = q11EdgeS002G031082P00AtanUp := by
  have hBridge1 : q11EdgeS002G031082P00AtanRatio = N3.frac (523515526000000000) (5742556741665413373) := rfl
  have hInt2 : 0 < (5742556741665413373 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((100236085433 : Int)-1) * 5742556741665413373 < (523515526000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2586921360376717863 rfl
  have hInt4 : (523515526000000000 : Int) * 1099511627776 ≤ (100236085433 : Int) * 5742556741665413373 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3155635381288695509 rfl
  have hBridge5 : (rup q11EdgeS002G031082P00AtanRatio) = N3.frac (100236085433) 1099511627776 := root129_rup_cert (100236085433 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G031082P00AtanUp = N3.frac (100236085433) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (100236085433 : Int) * 1099511627776 = (100236085433 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G031082P00AtanRatio) = q11EdgeS002G031082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G031082P00AtanH0 : Rat := ((1187147762362453755060965449354343771175713020416470119635042336837865794983161628660728537559121531564231552315331 : Rat) / (495 * 2 ^ 370))
def q11EdgeS002G031082P00AtanH1 : Rat := ((20902799328535346274791044610902655468274494975337177525031902401942987284584160909141530989 : Rat) / (495 * 2 ^ 296))
def q11EdgeS002G031082P00AtanH2 : Rat := ((663323020294673930753113654802608775974113130208660189676836466983011 : Rat) / (495 * 2 ^ 222))
def q11EdgeS002G031082P00AtanH3 : Rat := ((35097594829182310388277237994057677122926249759 : Rat) / (693 * 2 ^ 148))
def q11EdgeS002G031082P00AtanH4 : Rat := ((206371227505567814033255 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G031082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G031082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G031082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G031082P00AtanP1 : Rat := ((156988637855175041041 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G031082P00AtanP2 : Rat := ((24645432415623297910215653053476034363681 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G031082P00AtanP3 : Rat := ((3869052864280477721873549308894531380086427147467825494831921 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G031082P00AtanP4 : Rat := ((607397338953055625266649731093943171759715199386644631750368048651591174571869761 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G031082P00AtanP5 : Rat := ((95354480879098253863167635150617757846849046396028734567802525190566314049746459745357875467281861201 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G031082P00AtanP6 : Rat := ((14969570066596968762284770551314590700565341821644846296889688738260990777809630874523123575205193046733505742280040550241 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G031082P00AtanH6_exact : hsum (-q11EdgeS002G031082P00AtanDown ^ 2) 6 0 = q11EdgeS002G031082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G031082P00AtanDown = N3.frac (12529510679) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12529510679 : Int) * (12529510679 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156988637855175041041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanDown) = N3.frac (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P00AtanDown ^ 2) = (q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanDown) := pow_two q11EdgeS002G031082P00AtanDown
  have hBridge8 : (q11EdgeS002G031082P00AtanDown ^ 2) = N3.frac (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P00AtanDown ^ 2)) = N3.frac (-156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G031082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G031082P00AtanH5_exact : hsum (-q11EdgeS002G031082P00AtanDown ^ 2) 5 1 = q11EdgeS002G031082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G031082P00AtanDown = N3.frac (12529510679) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12529510679 : Int) * (12529510679 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156988637855175041041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanDown) = N3.frac (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P00AtanDown ^ 2) = (q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanDown) := pow_two q11EdgeS002G031082P00AtanDown
  have hBridge8 : (q11EdgeS002G031082P00AtanDown ^ 2) = N3.frac (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P00AtanDown ^ 2)) = N3.frac (-156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-156988637855175041041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P00AtanDown ^ 2)) * q11EdgeS002G031082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G031082P00AtanDown ^ 2)) * q11EdgeS002G031082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G031082P00AtanDown ^ 2)) * q11EdgeS002G031082P00AtanH6)) = q11EdgeS002G031082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P00AtanDown ^ 2) 5 0 q11EdgeS002G031082P00AtanH6 q11EdgeS002G031082P00AtanH5 q11EdgeS002G031082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9ca70e96774bd1a5 : q11EdgeS002G031082P00AtanH4 = N3.frac (206371227505567814033255) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G031082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P00AtanH4_exact : hsum (-q11EdgeS002G031082P00AtanDown ^ 2) 4 2 = q11EdgeS002G031082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G031082P00AtanDown = N3.frac (12529510679) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12529510679 : Int) * (12529510679 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156988637855175041041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanDown) = N3.frac (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P00AtanDown ^ 2) = (q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanDown) := pow_two q11EdgeS002G031082P00AtanDown
  have hBridge8 : (q11EdgeS002G031082P00AtanDown ^ 2) = N3.frac (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P00AtanDown ^ 2)) = N3.frac (-156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P00AtanH4 = N3.frac (206371227505567814033255) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9ca70e96774bd1a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-156988637855175041041 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-156988637855175041041 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P00AtanDown ^ 2)) * q11EdgeS002G031082P00AtanH5) = N3.frac (-156988637855175041041) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-156988637855175041041 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206371227505567814033255 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G031082P00AtanDown ^ 2)) * q11EdgeS002G031082P00AtanH5)) = N3.frac (206371227505567814033255) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206371227505567814033255 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206371227505567814033255 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G031082P00AtanDown ^ 2)) * q11EdgeS002G031082P00AtanH5)) = q11EdgeS002G031082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P00AtanDown ^ 2) 4 1 q11EdgeS002G031082P00AtanH5 q11EdgeS002G031082P00AtanH4 q11EdgeS002G031082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_65592757fb28ecbe : q11EdgeS002G031082P00AtanH3 = N3.frac (35097594829182310388277237994057677122926249759) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G031082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P00AtanH3_exact : hsum (-q11EdgeS002G031082P00AtanDown ^ 2) 3 3 = q11EdgeS002G031082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G031082P00AtanDown = N3.frac (12529510679) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12529510679 : Int) * (12529510679 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156988637855175041041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanDown) = N3.frac (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P00AtanDown ^ 2) = (q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanDown) := pow_two q11EdgeS002G031082P00AtanDown
  have hBridge8 : (q11EdgeS002G031082P00AtanDown ^ 2) = N3.frac (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P00AtanDown ^ 2)) = N3.frac (-156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P00AtanH3 = N3.frac (35097594829182310388277237994057677122926249759) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_65592757fb28ecbe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P00AtanH4 = N3.frac (206371227505567814033255) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9ca70e96774bd1a5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-156988637855175041041 : Int) * (206371227505567814033255 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-32397937898599523987905678545332500363818455 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P00AtanDown ^ 2)) * q11EdgeS002G031082P00AtanH4) = N3.frac (-32397937898599523987905678545332500363818455) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-32397937898599523987905678545332500363818455 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35097594829182310388277237994057677122926249759 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G031082P00AtanDown ^ 2)) * q11EdgeS002G031082P00AtanH4)) = N3.frac (35097594829182310388277237994057677122926249759) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35097594829182310388277237994057677122926249759 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35097594829182310388277237994057677122926249759 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G031082P00AtanDown ^ 2)) * q11EdgeS002G031082P00AtanH4)) = q11EdgeS002G031082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P00AtanDown ^ 2) 3 2 q11EdgeS002G031082P00AtanH4 q11EdgeS002G031082P00AtanH3 q11EdgeS002G031082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6219bc00989d873b : q11EdgeS002G031082P00AtanH2 = N3.frac (663323020294673930753113654802608775974113130208660189676836466983011) (((495 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G031082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P00AtanH2_exact : hsum (-q11EdgeS002G031082P00AtanDown ^ 2) 2 4 = q11EdgeS002G031082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G031082P00AtanDown = N3.frac (12529510679) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12529510679 : Int) * (12529510679 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156988637855175041041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanDown) = N3.frac (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P00AtanDown ^ 2) = (q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanDown) := pow_two q11EdgeS002G031082P00AtanDown
  have hBridge8 : (q11EdgeS002G031082P00AtanDown ^ 2) = N3.frac (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P00AtanDown ^ 2)) = N3.frac (-156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P00AtanH2 = N3.frac (663323020294673930753113654802608775974113130208660189676836466983011) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_6219bc00989d873b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P00AtanH3 = N3.frac (35097594829182310388277237994057677122926249759) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_65592757fb28ecbe
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-156988637855175041041 : Int) * (35097594829182310388277237994057677122926249759 : Int) * (((99 * 2 ^ 222 : Nat) : Int) : Int) = (-787131943460880832978993720225416639681238849843795846095577337017 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P00AtanDown ^ 2)) * q11EdgeS002G031082P00AtanH3) = N3.frac (-787131943460880832978993720225416639681238849843795846095577337017) (((99 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 222 : Nat) : Int) + (-787131943460880832978993720225416639681238849843795846095577337017 : Int) * 5) * (((495 * 2 ^ 222 : Nat) : Int) : Int) = (663323020294673930753113654802608775974113130208660189676836466983011 : Int) * 5 * ((99 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G031082P00AtanDown ^ 2)) * q11EdgeS002G031082P00AtanH3)) = N3.frac (663323020294673930753113654802608775974113130208660189676836466983011) (((495 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (663323020294673930753113654802608775974113130208660189676836466983011 : Int) * ((495 * 2 ^ 222 : Nat) : Int) = (663323020294673930753113654802608775974113130208660189676836466983011 : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G031082P00AtanDown ^ 2)) * q11EdgeS002G031082P00AtanH3)) = q11EdgeS002G031082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P00AtanDown ^ 2) 2 3 q11EdgeS002G031082P00AtanH3 q11EdgeS002G031082P00AtanH2 q11EdgeS002G031082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_82e7705b5807021f : q11EdgeS002G031082P00AtanH1 = N3.frac (20902799328535346274791044610902655468274494975337177525031902401942987284584160909141530989) (((495 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G031082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P00AtanH1_exact : hsum (-q11EdgeS002G031082P00AtanDown ^ 2) 1 5 = q11EdgeS002G031082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G031082P00AtanDown = N3.frac (12529510679) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12529510679 : Int) * (12529510679 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156988637855175041041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanDown) = N3.frac (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P00AtanDown ^ 2) = (q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanDown) := pow_two q11EdgeS002G031082P00AtanDown
  have hBridge8 : (q11EdgeS002G031082P00AtanDown ^ 2) = N3.frac (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P00AtanDown ^ 2)) = N3.frac (-156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P00AtanH1 = N3.frac (20902799328535346274791044610902655468274494975337177525031902401942987284584160909141530989) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_82e7705b5807021f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P00AtanH2 = N3.frac (663323020294673930753113654802608775974113130208660189676836466983011) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_6219bc00989d873b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-156988637855175041041 : Int) * (663323020294673930753113654802608775974113130208660189676836466983011 : Int) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (-104134177414041489852301550819056817568772834342790059653295982024069869225248873374754451 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P00AtanDown ^ 2)) * q11EdgeS002G031082P00AtanH2) = N3.frac (-104134177414041489852301550819056817568772834342790059653295982024069869225248873374754451) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 296 : Nat) : Int) + (-104134177414041489852301550819056817568772834342790059653295982024069869225248873374754451 : Int) * 3) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (20902799328535346274791044610902655468274494975337177525031902401942987284584160909141530989 : Int) * 3 * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G031082P00AtanDown ^ 2)) * q11EdgeS002G031082P00AtanH2)) = N3.frac (20902799328535346274791044610902655468274494975337177525031902401942987284584160909141530989) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (20902799328535346274791044610902655468274494975337177525031902401942987284584160909141530989 : Int) * ((495 * 2 ^ 296 : Nat) : Int) = (20902799328535346274791044610902655468274494975337177525031902401942987284584160909141530989 : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G031082P00AtanDown ^ 2)) * q11EdgeS002G031082P00AtanH2)) = q11EdgeS002G031082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P00AtanDown ^ 2) 1 4 q11EdgeS002G031082P00AtanH2 q11EdgeS002G031082P00AtanH1 q11EdgeS002G031082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a08edde2a17e225f : q11EdgeS002G031082P00AtanH0 = N3.frac (1187147762362453755060965449354343771175713020416470119635042336837865794983161628660728537559121531564231552315331) (((495 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G031082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P00AtanH0_exact : hsum (-q11EdgeS002G031082P00AtanDown ^ 2) 0 6 = q11EdgeS002G031082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G031082P00AtanDown = N3.frac (12529510679) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12529510679 : Int) * (12529510679 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156988637855175041041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanDown) = N3.frac (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P00AtanDown ^ 2) = (q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanDown) := pow_two q11EdgeS002G031082P00AtanDown
  have hBridge8 : (q11EdgeS002G031082P00AtanDown ^ 2) = N3.frac (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P00AtanDown ^ 2)) = N3.frac (-156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P00AtanH0 = N3.frac (1187147762362453755060965449354343771175713020416470119635042336837865794983161628660728537559121531564231552315331) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a08edde2a17e225f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P00AtanH1 = N3.frac (20902799328535346274791044610902655468274494975337177525031902401942987284584160909141530989) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_82e7705b5807021f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-156988637855175041041 : Int) * (20902799328535346274791044610902655468274494975337177525031902401942987284584160909141530989 : Int) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (-3281501993946831491654475546235381260472949974179056429069310812380315666931099162151210742150028628595648319549 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P00AtanDown ^ 2)) * q11EdgeS002G031082P00AtanH1) = N3.frac (-3281501993946831491654475546235381260472949974179056429069310812380315666931099162151210742150028628595648319549) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 370 : Nat) : Int) + (-3281501993946831491654475546235381260472949974179056429069310812380315666931099162151210742150028628595648319549 : Int) * 1) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (1187147762362453755060965449354343771175713020416470119635042336837865794983161628660728537559121531564231552315331 : Int) * 1 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G031082P00AtanDown ^ 2)) * q11EdgeS002G031082P00AtanH1)) = N3.frac (1187147762362453755060965449354343771175713020416470119635042336837865794983161628660728537559121531564231552315331) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1187147762362453755060965449354343771175713020416470119635042336837865794983161628660728537559121531564231552315331 : Int) * ((495 * 2 ^ 370 : Nat) : Int) = (1187147762362453755060965449354343771175713020416470119635042336837865794983161628660728537559121531564231552315331 : Int) * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G031082P00AtanDown ^ 2)) * q11EdgeS002G031082P00AtanH1)) = q11EdgeS002G031082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P00AtanDown ^ 2) 0 5 q11EdgeS002G031082P00AtanH1 q11EdgeS002G031082P00AtanH0 q11EdgeS002G031082P00AtanH1_exact hBridge33
theorem q11EdgeS002G031082P00AtanP0_exact : (q11EdgeS002G031082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G031082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G031082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G031082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7176c533b573864f : q11EdgeS002G031082P00AtanP1 = N3.frac (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G031082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P00AtanP1_exact : (q11EdgeS002G031082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G031082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G031082P00AtanP1 = N3.frac (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_7176c533b573864f
  have hBridge2 : q11EdgeS002G031082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G031082P00AtanDown = N3.frac (12529510679) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12529510679 : Int) * (12529510679 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156988637855175041041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanDown) = N3.frac (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P00AtanDown ^ 2) = (q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanDown) := pow_two q11EdgeS002G031082P00AtanDown
  have hBridge10 : (q11EdgeS002G031082P00AtanDown ^ 2) = N3.frac (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (156988637855175041041 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156988637855175041041 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P00AtanP0 * (q11EdgeS002G031082P00AtanDown ^ 2)) = N3.frac (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (156988637855175041041 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (156988637855175041041 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P00AtanP0 * (q11EdgeS002G031082P00AtanDown ^ 2)) = q11EdgeS002G031082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P00AtanDown ^ 2) 0 q11EdgeS002G031082P00AtanP0 q11EdgeS002G031082P00AtanP1 q11EdgeS002G031082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ad1b4b9ec20813cf : q11EdgeS002G031082P00AtanP2 = N3.frac (24645432415623297910215653053476034363681) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G031082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P00AtanP2_exact : (q11EdgeS002G031082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G031082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G031082P00AtanP2 = N3.frac (24645432415623297910215653053476034363681) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ad1b4b9ec20813cf
  have hBridge2 : q11EdgeS002G031082P00AtanP1 = N3.frac (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_7176c533b573864f
  have hBridge3 : q11EdgeS002G031082P00AtanDown = N3.frac (12529510679) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12529510679 : Int) * (12529510679 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156988637855175041041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanDown) = N3.frac (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P00AtanDown ^ 2) = (q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanDown) := pow_two q11EdgeS002G031082P00AtanDown
  have hBridge10 : (q11EdgeS002G031082P00AtanDown ^ 2) = N3.frac (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (156988637855175041041 : Int) * (156988637855175041041 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (24645432415623297910215653053476034363681 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P00AtanP1 * (q11EdgeS002G031082P00AtanDown ^ 2)) = N3.frac (24645432415623297910215653053476034363681) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24645432415623297910215653053476034363681 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (24645432415623297910215653053476034363681 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P00AtanP1 * (q11EdgeS002G031082P00AtanDown ^ 2)) = q11EdgeS002G031082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P00AtanDown ^ 2) 1 q11EdgeS002G031082P00AtanP1 q11EdgeS002G031082P00AtanP2 q11EdgeS002G031082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4e465edb6348e202 : q11EdgeS002G031082P00AtanP3 = N3.frac (3869052864280477721873549308894531380086427147467825494831921) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G031082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P00AtanP3_exact : (q11EdgeS002G031082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G031082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G031082P00AtanP3 = N3.frac (3869052864280477721873549308894531380086427147467825494831921) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4e465edb6348e202
  have hBridge2 : q11EdgeS002G031082P00AtanP2 = N3.frac (24645432415623297910215653053476034363681) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ad1b4b9ec20813cf
  have hBridge3 : q11EdgeS002G031082P00AtanDown = N3.frac (12529510679) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12529510679 : Int) * (12529510679 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156988637855175041041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanDown) = N3.frac (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P00AtanDown ^ 2) = (q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanDown) := pow_two q11EdgeS002G031082P00AtanDown
  have hBridge10 : (q11EdgeS002G031082P00AtanDown ^ 2) = N3.frac (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24645432415623297910215653053476034363681 : Int) * (156988637855175041041 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (3869052864280477721873549308894531380086427147467825494831921 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P00AtanP2 * (q11EdgeS002G031082P00AtanDown ^ 2)) = N3.frac (3869052864280477721873549308894531380086427147467825494831921) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3869052864280477721873549308894531380086427147467825494831921 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (3869052864280477721873549308894531380086427147467825494831921 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P00AtanP2 * (q11EdgeS002G031082P00AtanDown ^ 2)) = q11EdgeS002G031082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P00AtanDown ^ 2) 2 q11EdgeS002G031082P00AtanP2 q11EdgeS002G031082P00AtanP3 q11EdgeS002G031082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f65403fd20253ba6 : q11EdgeS002G031082P00AtanP4 = N3.frac (607397338953055625266649731093943171759715199386644631750368048651591174571869761) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G031082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P00AtanP4_exact : (q11EdgeS002G031082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G031082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G031082P00AtanP4 = N3.frac (607397338953055625266649731093943171759715199386644631750368048651591174571869761) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f65403fd20253ba6
  have hBridge2 : q11EdgeS002G031082P00AtanP3 = N3.frac (3869052864280477721873549308894531380086427147467825494831921) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4e465edb6348e202
  have hBridge3 : q11EdgeS002G031082P00AtanDown = N3.frac (12529510679) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12529510679 : Int) * (12529510679 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156988637855175041041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanDown) = N3.frac (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P00AtanDown ^ 2) = (q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanDown) := pow_two q11EdgeS002G031082P00AtanDown
  have hBridge10 : (q11EdgeS002G031082P00AtanDown ^ 2) = N3.frac (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3869052864280477721873549308894531380086427147467825494831921 : Int) * (156988637855175041041 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (607397338953055625266649731093943171759715199386644631750368048651591174571869761 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P00AtanP3 * (q11EdgeS002G031082P00AtanDown ^ 2)) = N3.frac (607397338953055625266649731093943171759715199386644631750368048651591174571869761) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (607397338953055625266649731093943171759715199386644631750368048651591174571869761 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (607397338953055625266649731093943171759715199386644631750368048651591174571869761 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P00AtanP3 * (q11EdgeS002G031082P00AtanDown ^ 2)) = q11EdgeS002G031082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P00AtanDown ^ 2) 3 q11EdgeS002G031082P00AtanP3 q11EdgeS002G031082P00AtanP4 q11EdgeS002G031082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3632f3586169db4c : q11EdgeS002G031082P00AtanP5 = N3.frac (95354480879098253863167635150617757846849046396028734567802525190566314049746459745357875467281861201) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G031082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P00AtanP5_exact : (q11EdgeS002G031082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G031082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G031082P00AtanP5 = N3.frac (95354480879098253863167635150617757846849046396028734567802525190566314049746459745357875467281861201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3632f3586169db4c
  have hBridge2 : q11EdgeS002G031082P00AtanP4 = N3.frac (607397338953055625266649731093943171759715199386644631750368048651591174571869761) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f65403fd20253ba6
  have hBridge3 : q11EdgeS002G031082P00AtanDown = N3.frac (12529510679) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12529510679 : Int) * (12529510679 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156988637855175041041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanDown) = N3.frac (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P00AtanDown ^ 2) = (q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanDown) := pow_two q11EdgeS002G031082P00AtanDown
  have hBridge10 : (q11EdgeS002G031082P00AtanDown ^ 2) = N3.frac (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (607397338953055625266649731093943171759715199386644631750368048651591174571869761 : Int) * (156988637855175041041 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (95354480879098253863167635150617757846849046396028734567802525190566314049746459745357875467281861201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P00AtanP4 * (q11EdgeS002G031082P00AtanDown ^ 2)) = N3.frac (95354480879098253863167635150617757846849046396028734567802525190566314049746459745357875467281861201) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95354480879098253863167635150617757846849046396028734567802525190566314049746459745357875467281861201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (95354480879098253863167635150617757846849046396028734567802525190566314049746459745357875467281861201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P00AtanP4 * (q11EdgeS002G031082P00AtanDown ^ 2)) = q11EdgeS002G031082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P00AtanDown ^ 2) 4 q11EdgeS002G031082P00AtanP4 q11EdgeS002G031082P00AtanP5 q11EdgeS002G031082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_83b62f41955b3e2b : q11EdgeS002G031082P00AtanP6 = N3.frac (14969570066596968762284770551314590700565341821644846296889688738260990777809630874523123575205193046733505742280040550241) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G031082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P00AtanP6_exact : (q11EdgeS002G031082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G031082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G031082P00AtanP6 = N3.frac (14969570066596968762284770551314590700565341821644846296889688738260990777809630874523123575205193046733505742280040550241) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_83b62f41955b3e2b
  have hBridge2 : q11EdgeS002G031082P00AtanP5 = N3.frac (95354480879098253863167635150617757846849046396028734567802525190566314049746459745357875467281861201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3632f3586169db4c
  have hBridge3 : q11EdgeS002G031082P00AtanDown = N3.frac (12529510679) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12529510679 : Int) * (12529510679 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156988637855175041041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanDown) = N3.frac (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P00AtanDown ^ 2) = (q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanDown) := pow_two q11EdgeS002G031082P00AtanDown
  have hBridge10 : (q11EdgeS002G031082P00AtanDown ^ 2) = N3.frac (156988637855175041041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95354480879098253863167635150617757846849046396028734567802525190566314049746459745357875467281861201 : Int) * (156988637855175041041 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (14969570066596968762284770551314590700565341821644846296889688738260990777809630874523123575205193046733505742280040550241 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P00AtanP5 * (q11EdgeS002G031082P00AtanDown ^ 2)) = N3.frac (14969570066596968762284770551314590700565341821644846296889688738260990777809630874523123575205193046733505742280040550241) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14969570066596968762284770551314590700565341821644846296889688738260990777809630874523123575205193046733505742280040550241 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (14969570066596968762284770551314590700565341821644846296889688738260990777809630874523123575205193046733505742280040550241 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P00AtanP5 * (q11EdgeS002G031082P00AtanDown ^ 2)) = q11EdgeS002G031082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P00AtanDown ^ 2) 5 q11EdgeS002G031082P00AtanP5 q11EdgeS002G031082P00AtanP6 q11EdgeS002G031082P00AtanP5_exact hBridge19
def q11EdgeS002G031082P00AtanSeries : QI := ⟨((3652598364410373548011731983610260981632654712720051271831258233927187015062143496128121279949882538332317149984445230960786432391872181639641278503 : Rat) / (6435 * 2 ^ 481)), ((3652598364447099914964316278953544868436385458950450198741461744044241716027449633437775972784260267963444163412077729009303810230561582257773238233 : Rat) / (6435 * 2 ^ 481))⟩
def q11EdgeS002G031082P00AtanShifted : QI := ⟨((3652598364410373548011731983610260981632654712720051271831258233927187015062143496128121279949882538332317149984445230960786432391872181639641278503 : Rat) / (6435 * 2 ^ 481)), ((3652598364447099914964316278953544868436385458950450198741461744044241716027449633437775972784260267963444163412077729009303810230561582257773238233 : Rat) / (6435 * 2 ^ 481))⟩
def q11EdgeS002G031082P00AtanPositive : QI := ⟨((1134054844159100120815502544666659230619006321039985103157926219878759312768560422265183331559534177271814721488614154417230347577789072125075855890563500586903627 : Rat) / (122737884521484375 * 2 ^ 481)), ((1134054844159800620677285931174763898032586958551573947050693664500752293621127959337585281713408186352432029364433707914404653319220344952252026944735295500375989 : Rat) / (122737884521484375 * 2 ^ 481))⟩
def q11EdgeS002G031082P00AtanValue : QI := ⟨((1627149048565 : Rat) / 1099511627776), ((1627149048567 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_310c4bf9419542f1 : q11EdgeS002G031082P00AtanSeries.lo = N3.frac (3652598364410373548011731983610260981632654712720051271831258233927187015062143496128121279949882538332317149984445230960786432391872181639641278503) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G031082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_64a8c9b4186dd152 : q11EdgeS002G031082P00AtanSeries.hi = N3.frac (3652598364447099914964316278953544868436385458950450198741461744044241716027449633437775972784260267963444163412077729009303810230561582257773238233) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G031082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P00AtanSeries_exact : atser q11EdgeS002G031082P00AtanRatio = q11EdgeS002G031082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G031082P00AtanRatio q11EdgeS002G031082P00AtanDown q11EdgeS002G031082P00AtanUp q11EdgeS002G031082P00AtanH0 q11EdgeS002G031082P00AtanP6 q11EdgeS002G031082P00AtanSeries
    q11EdgeS002G031082P00AtanDown_exact q11EdgeS002G031082P00AtanUp_exact q11EdgeS002G031082P00AtanH0_exact q11EdgeS002G031082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P00AtanDown = N3.frac (12529510679) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G031082P00AtanUp = N3.frac (100236085433) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G031082P00AtanH0 = N3.frac (1187147762362453755060965449354343771175713020416470119635042336837865794983161628660728537559121531564231552315331) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a08edde2a17e225f
  have hBridge7 : q11EdgeS002G031082P00AtanP6 = N3.frac (14969570066596968762284770551314590700565341821644846296889688738260990777809630874523123575205193046733505742280040550241) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_83b62f41955b3e2b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (12529510679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12529510679 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G031082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (12529510679 : Int) * (1187147762362453755060965449354343771175713020416470119635042336837865794983161628660728537559121531564231552315331 : Int) * (((495 * 2 ^ 407 : Nat) : Int) : Int) = (14874380566071318592680016893735283935983228674747507391451670542027154569810348251487630679267065823592874809163686939919749 : Int) * 137438953472 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanH0) = N3.frac (14874380566071318592680016893735283935983228674747507391451670542027154569810348251487630679267065823592874809163686939919749) (((495 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12529510679 : Int) * (14969570066596968762284770551314590700565341821644846296889688738260990777809630874523123575205193046733505742280040550241 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (187561388009465461296076445061760881671247541691584415022192959531027119839686286271385585867970125895304006265005589882797645523639 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanP6) = N3.frac (187561388009465461296076445061760881671247541691584415022192959531027119839686286271385585867970125895304006265005589882797645523639) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (187561388009465461296076445061760881671247541691584415022192959531027119839686286271385585867970125895304006265005589882797645523639 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (187561388009465461296076445061760881671247541691584415022192959531027119839686286271385585867970125895304006265005589882797645523639 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanP6) / (13 : Rat)) = N3.frac (187561388009465461296076445061760881671247541691584415022192959531027119839686286271385585867970125895304006265005589882797645523639) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((14874380566071318592680016893735283935983228674747507391451670542027154569810348251487630679267065823592874809163686939919749 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (187561388009465461296076445061760881671247541691584415022192959531027119839686286271385585867970125895304006265005589882797645523639 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (3652598364410373548011731983610260981632654712720051271831258233927187015062143496128121279949882538332317149984445230960786432391872181639641278503 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanH0) - ((q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanP6) / (13 : Rat))) = N3.frac (3652598364410373548011731983610260981632654712720051271831258233927187015062143496128121279949882538332317149984445230960786432391872181639641278503) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((14874380566071318592680016893735283935983228674747507391451670542027154569810348251487630679267065823592874809163686939919749 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (187561388009465461296076445061760881671247541691584415022192959531027119839686286271385585867970125895304006265005589882797645523639 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (3652598364410559233785861354416944097313265855992905806897532902498058986092079212976762569373291210062326440409081581926988787925856151308709681113 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanH0) + ((q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanP6) / (13 : Rat))) = N3.frac (3652598364410559233785861354416944097313265855992905806897532902498058986092079212976762569373291210062326440409081581926988787925856151308709681113) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((100236085433 : Int) * 137438953472 - (12529510679 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS002G031082P00AtanUp - q11EdgeS002G031082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((3652598364410559233785861354416944097313265855992905806897532902498058986092079212976762569373291210062326440409081581926988787925856151308709681113 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 481 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (3652598364447099914964316278953544868436385458950450198741461744044241716027449633437775972784260267963444163412077729009303810230561582257773238233 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanH0) + ((q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G031082P00AtanUp - q11EdgeS002G031082P00AtanDown)) = N3.frac (3652598364447099914964316278953544868436385458950450198741461744044241716027449633437775972784260267963444163412077729009303810230561582257773238233) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G031082P00AtanSeries.lo = N3.frac (3652598364410373548011731983610260981632654712720051271831258233927187015062143496128121279949882538332317149984445230960786432391872181639641278503) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_310c4bf9419542f1
  have hBridge52 : q11EdgeS002G031082P00AtanSeries.hi = N3.frac (3652598364447099914964316278953544868436385458950450198741461744044241716027449633437775972784260267963444163412077729009303810230561582257773238233) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_64a8c9b4186dd152
  have hInt53 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (3652598364410373548011731983610260981632654712720051271831258233927187015062143496128121279949882538332317149984445230960786432391872181639641278503 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (3652598364410373548011731983610260981632654712720051271831258233927187015062143496128121279949882538332317149984445230960786432391872181639641278503 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanH0) - ((q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanP6) / (13 : Rat))) = q11EdgeS002G031082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (3652598364447099914964316278953544868436385458950450198741461744044241716027449633437775972784260267963444163412077729009303810230561582257773238233 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (3652598364447099914964316278953544868436385458950450198741461744044241716027449633437775972784260267963444163412077729009303810230561582257773238233 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanH0) + ((q11EdgeS002G031082P00AtanDown * q11EdgeS002G031082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G031082P00AtanUp - q11EdgeS002G031082P00AtanDown)) = q11EdgeS002G031082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_285e31602bfbecaf : q11EdgeS002G031082P00AtanShifted.lo = N3.frac (3652598364410373548011731983610260981632654712720051271831258233927187015062143496128121279949882538332317149984445230960786432391872181639641278503) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G031082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1a1ff5c79ccb7e01 : q11EdgeS002G031082P00AtanShifted.hi = N3.frac (3652598364447099914964316278953544868436385458950450198741461744044241716027449633437775972784260267963444163412077729009303810230561582257773238233) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G031082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P00AtanShifted_exact : atanS q11EdgeS002G031082P00AtanReduced = q11EdgeS002G031082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G031082P00AtanReduced q11EdgeS002G031082P00AtanRatio q11EdgeS002G031082P00AtanIndex q11EdgeS002G031082P00AtanSeries q11EdgeS002G031082P00AtanShifted
    q11EdgeS002G031082P00AtanIndex_exact q11EdgeS002G031082P00AtanRatio_exact q11EdgeS002G031082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P00AtanSeries.lo = N3.frac (3652598364410373548011731983610260981632654712720051271831258233927187015062143496128121279949882538332317149984445230960786432391872181639641278503) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_310c4bf9419542f1
  have hBridge5 : q11EdgeS002G031082P00AtanSeries.hi = N3.frac (3652598364447099914964316278953544868436385458950450198741461744044241716027449633437775972784260267963444163412077729009303810230561582257773238233) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_64a8c9b4186dd152
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (3652598364410373548011731983610260981632654712720051271831258233927187015062143496128121279949882538332317149984445230960786432391872181639641278503 : Int) * 1) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (3652598364410373548011731983610260981632654712720051271831258233927187015062143496128121279949882538332317149984445230960786432391872181639641278503 : Int) * 1 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G031082P00AtanSeries.lo) = N3.frac (3652598364410373548011731983610260981632654712720051271831258233927187015062143496128121279949882538332317149984445230960786432391872181639641278503) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (3652598364447099914964316278953544868436385458950450198741461744044241716027449633437775972784260267963444163412077729009303810230561582257773238233 : Int) * 1) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (3652598364447099914964316278953544868436385458950450198741461744044241716027449633437775972784260267963444163412077729009303810230561582257773238233 : Int) * 1 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G031082P00AtanSeries.hi) = N3.frac (3652598364447099914964316278953544868436385458950450198741461744044241716027449633437775972784260267963444163412077729009303810230561582257773238233) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G031082P00AtanShifted.lo = N3.frac (3652598364410373548011731983610260981632654712720051271831258233927187015062143496128121279949882538332317149984445230960786432391872181639641278503) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_285e31602bfbecaf
  have hBridge17 : q11EdgeS002G031082P00AtanShifted.hi = N3.frac (3652598364447099914964316278953544868436385458950450198741461744044241716027449633437775972784260267963444163412077729009303810230561582257773238233) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1a1ff5c79ccb7e01
  have hInt18 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (3652598364410373548011731983610260981632654712720051271831258233927187015062143496128121279949882538332317149984445230960786432391872181639641278503 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (3652598364410373548011731983610260981632654712720051271831258233927187015062143496128121279949882538332317149984445230960786432391872181639641278503 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G031082P00AtanSeries.lo) = q11EdgeS002G031082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (3652598364447099914964316278953544868436385458950450198741461744044241716027449633437775972784260267963444163412077729009303810230561582257773238233 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (3652598364447099914964316278953544868436385458950450198741461744044241716027449633437775972784260267963444163412077729009303810230561582257773238233 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G031082P00AtanSeries.hi) = q11EdgeS002G031082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G031082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2ab9a82479cbdf37 : q11EdgeS002G031082P00AtanPositive.lo = N3.frac (1134054844159100120815502544666659230619006321039985103157926219878759312768560422265183331559534177271814721488614154417230347577789072125075855890563500586903627) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G031082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_61d4f93703d76e2e : q11EdgeS002G031082P00AtanPositive.hi = N3.frac (1134054844159800620677285931174763898032586958551573947050693664500752293621127959337585281713408186352432029364433707914404653319220344952252026944735295500375989) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G031082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P00AtanPositive_exact : atanP q11EdgeS002G031082P00AtanMagnitude = q11EdgeS002G031082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G031082P00AtanMagnitude q11EdgeS002G031082P00AtanReduced q11EdgeS002G031082P00AtanShifted q11EdgeS002G031082P00AtanPositive
    q11EdgeS002G031082P00AtanReduced_exact q11EdgeS002G031082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P00AtanMagnitude = N3.frac (5742556741665413373) (523515526000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (523515526000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523515525999999999 rfl
  have hInt7 : (1 : Int) * 523515526000000000 < (5742556741665413373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5219041215665413372 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G031082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G031082P00AtanShifted.lo = N3.frac (3652598364410373548011731983610260981632654712720051271831258233927187015062143496128121279949882538332317149984445230960786432391872181639641278503) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_285e31602bfbecaf
  have hBridge24 : q11EdgeS002G031082P00AtanShifted.hi = N3.frac (3652598364447099914964316278953544868436385458950450198741461744044241716027449633437775972784260267963444163412077729009303810230561582257773238233) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1a1ff5c79ccb7e01
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) - (3652598364447099914964316278953544868436385458950450198741461744044241716027449633437775972784260267963444163412077729009303810230561582257773238233 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) = (1134054844159100120815502544666659230619006321039985103157926219878759312768560422265183331559534177271814721488614154417230347577789072125075855890563500586903627 : Int) * 100000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G031082P00AtanShifted.hi) = N3.frac (1134054844159100120815502544666659230619006321039985103157926219878759312768560422265183331559534177271814721488614154417230347577789072125075855890563500586903627) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) - (3652598364410373548011731983610260981632654712720051271831258233927187015062143496128121279949882538332317149984445230960786432391872181639641278503 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) = (1134054844159800620677285931174763898032586958551573947050693664500752293621127959337585281713408186352432029364433707914404653319220344952252026944735295500375989 : Int) * 200000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G031082P00AtanShifted.lo) = N3.frac (1134054844159800620677285931174763898032586958551573947050693664500752293621127959337585281713408186352432029364433707914404653319220344952252026944735295500375989) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G031082P00AtanPositive.lo = N3.frac (1134054844159100120815502544666659230619006321039985103157926219878759312768560422265183331559534177271814721488614154417230347577789072125075855890563500586903627) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2ab9a82479cbdf37
  have hBridge46 : q11EdgeS002G031082P00AtanPositive.hi = N3.frac (1134054844159800620677285931174763898032586958551573947050693664500752293621127959337585281713408186352432029364433707914404653319220344952252026944735295500375989) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_61d4f93703d76e2e
  have hInt47 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (1134054844159100120815502544666659230619006321039985103157926219878759312768560422265183331559534177271814721488614154417230347577789072125075855890563500586903627 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) = (1134054844159100120815502544666659230619006321039985103157926219878759312768560422265183331559534177271814721488614154417230347577789072125075855890563500586903627 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G031082P00AtanShifted.hi) = q11EdgeS002G031082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (1134054844159800620677285931174763898032586958551573947050693664500752293621127959337585281713408186352432029364433707914404653319220344952252026944735295500375989 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) = (1134054844159800620677285931174763898032586958551573947050693664500752293621127959337585281713408186352432029364433707914404653319220344952252026944735295500375989 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G031082P00AtanShifted.lo) = q11EdgeS002G031082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G031082P00AtanValue_exact : atanI q11EdgeS002G031082P00AtanArgument = q11EdgeS002G031082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G031082P00AtanArgument q11EdgeS002G031082P00AtanMagnitude q11EdgeS002G031082P00AtanPositive q11EdgeS002G031082P00AtanValue
    q11EdgeS002G031082P00AtanMagnitude_exact q11EdgeS002G031082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P00AtanArgument = N3.frac (5742556741665413373) (523515526000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (523515526000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523515525999999999 rfl
  have hInt7 : (0 : Int) * 523515526000000000 ≤ (5742556741665413373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5742556741665413373 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G031082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G031082P00AtanPositive.lo = N3.frac (1134054844159100120815502544666659230619006321039985103157926219878759312768560422265183331559534177271814721488614154417230347577789072125075855890563500586903627) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2ab9a82479cbdf37
  have hBridge10 : q11EdgeS002G031082P00AtanPositive.hi = N3.frac (1134054844159800620677285931174763898032586958551573947050693664500752293621127959337585281713408186352432029364433707914404653319220344952252026944735295500375989) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_61d4f93703d76e2e
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1627149048565 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) ≤ (1134054844159100120815502544666659230619006321039985103157926219878759312768560422265183331559534177271814721488614154417230347577789072125075855890563500586903627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 182346899636912108914973987755080064765745860704409743412117651814248737375845984982147037168912053201839029525224215896460028462141286964016648199138270408343552 rfl
  have hInt13 : (1134054844159100120815502544666659230619006321039985103157926219878759312768560422265183331559534177271814721488614154417230347577789072125075855890563500586903627 : Int) * 1099511627776 < ((1627149048565 : Int)+1) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 583966726510678910102839815868845151050455503738380835650484392679970742730705824919058779985536297109954728934486920667116010794764082449205751800861729591656447 rfl
  have hBridge14 : (rdn q11EdgeS002G031082P00AtanPositive.lo) = N3.frac (1627149048565) 1099511627776 := root129_rdn_cert (1627149048565 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1627149048567 : Int)-1) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) < (1134054844159800620677285931174763898032586958551573947050693664500752293621127959337585281713408186352432029364433707914404653319220344952252026944735295500375989 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 186241016775635403737079668620305407952400308840308594096954993772962212721187954923766616663005096351347406793147401496685339445265282842238349058772085415870463 rfl
  have hInt17 : (1134054844159800620677285931174763898032586958551573947050693664500752293621127959337585281713408186352432029364433707914404653319220344952252026944735295500375989 : Int) * 1099511627776 ≤ (1627149048567 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 580072609371955615280734135003619807863801055602481984965647050721257267385363854977439200491443253960446351666563735066890699811640086570984050941227914584129536 rfl
  have hBridge18 : (rup q11EdgeS002G031082P00AtanPositive.hi) = N3.frac (1627149048567) 1099511627776 := root129_rup_cert (1627149048567 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G031082P00AtanValue.lo = N3.frac (1627149048565) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G031082P00AtanValue.hi = N3.frac (1627149048567) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1627149048565 : Int) * 1099511627776 = (1627149048565 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G031082P00AtanPositive.lo) = q11EdgeS002G031082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1627149048567 : Int) * 1099511627776 = (1627149048567 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G031082P00AtanPositive.hi) = q11EdgeS002G031082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G031082P00 : EV := ⟨⟨((-237860344487 : Rat) / 1099511627776), ((-59465086121 : Rat) / 274877906944)⟩, ⟨((1679814206845 : Rat) / 2199023255552), ((1679814206847 : Rat) / 2199023255552)⟩, ⟨((1627149048565 : Rat) / 1099511627776), ((1627149048567 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G031082P00AtU_exact : edge q11EdgeS002G031082P00U q11EdgeS002G031082Y = q11EdgeS002G031082P00 := by
  refine q11Edge082_exact q11EdgeS002G031082P00U q11EdgeS002G031082Y q11EdgeS002G031082P00LogArgument q11EdgeS002G031082P00AtanArgument q11EdgeS002G031082P00LogValue q11EdgeS002G031082P00AtanValue q11EdgeS002G031082P00
    q11EdgeS002G031082P00LogArgument_exact q11EdgeS002G031082P00AtanArgument_exact q11EdgeS002G031082P00LogValue_exact q11EdgeS002G031082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P00U = N3.frac (17227670224996240119) (8058795039989405000) := rfl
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
  have hInt18 : (0 : Int) * 8058795039989405000 ≤ (17227670224996240119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17227670224996240119 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G031082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1611759007997881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1611759007997880 rfl
  have hInt22 : (0 : Int) * 1611759007997881 ≤ (314109315600000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 314109315600000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G031082P00LogValue.lo = N3.frac (1679814206845) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G031082P00LogValue.hi = N3.frac (1679814206847) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1679814206845 : Int) * (2199023255552 : Int) = (1679814206845 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P00LogValue.lo) = N3.frac (1679814206845) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1679814206847 : Int) * (2199023255552 : Int) = (1679814206847 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P00LogValue.hi) = N3.frac (1679814206847) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G031082P00AtanValue.lo = N3.frac (1627149048565) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G031082P00AtanValue.hi = N3.frac (1627149048567) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1679814206845 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-519209048707 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P00LogValue.lo) - (1 : Rat)) = N3.frac (-519209048707) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17721477704663811410687426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (17227670224996240119 : Int) * (-519209048707 : Int) * (17721477704663811410687426560000 : Int) = (-8944762268958206484837738476133 : Int) * 8058795039989405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P00LogValue.lo) - (1 : Rat))) = N3.frac (-8944762268958206484837738476133) (17721477704663811410687426560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (314109315600000 : Int) * (1627149048565 : Int) * (13844904456768602664599552 : Int) = (3992989640812057125890625 : Int) * 1611759007997881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G031082Y * q11EdgeS002G031082P00AtanValue.lo) = N3.frac (3992989640812057125890625) (13844904456768602664599552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17721477704663811410687426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17721477704663811410687426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8944762268958206484837738476133 : Int) * 13844904456768602664599552 + (3992989640812057125890625 : Int) * 17721477704663811410687426560000) * (17721477704663811410687426560000 : Int) = (-3833735528718773363697738476133 : Int) * 17721477704663811410687426560000 * 13844904456768602664599552 := rfl
  have hBridge57 : ((q11EdgeS002G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P00AtanValue.lo)) = N3.frac (-3833735528718773363697738476133) (17721477704663811410687426560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1679814206847 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-519209048705 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P00LogValue.hi) - (1 : Rat)) = N3.frac (-519209048705) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3544295540932762282137485312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (17227670224996240119 : Int) * (-519209048705 : Int) * (3544295540932762282137485312000 : Int) = (-1788952453784750228877549199179 : Int) * 8058795039989405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1788952453784750228877549199179) (3544295540932762282137485312000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (314109315600000 : Int) * (1627149048567 : Int) * (13844904456768602664599552 : Int) = (3992989640816965083946875 : Int) * 1611759007997881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G031082Y * q11EdgeS002G031082P00AtanValue.hi) = N3.frac (3992989640816965083946875) (13844904456768602664599552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3544295540932762282137485312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3544295540932762282137485312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1788952453784750228877549199179 : Int) * 13844904456768602664599552 + (3992989640816965083946875 : Int) * 3544295540932762282137485312000) * (3544295540932762282137485312000 : Int) = (-766747105735607167387149199179 : Int) * 3544295540932762282137485312000 * 13844904456768602664599552 := rfl
  have hBridge77 : ((q11EdgeS002G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P00AtanValue.hi)) = N3.frac (-766747105735607167387149199179) (3544295540932762282137485312000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17721477704663811410687426560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-237860344487 : Int) * 17721477704663811410687426560000 ≤ (-3833735528718773363697738476133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5761731819181416698172818849792 rfl
  have hInt80 : (-3833735528718773363697738476133 : Int) * 1099511627776 < ((-237860344487 : Int)+1) * 17721477704663811410687426560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11959745885482394712514607710207 rfl
  have hBridge81 : (rdn ((q11EdgeS002G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P00AtanValue.lo))) = N3.frac (-237860344487) 1099511627776 := root129_rdn_cert (-237860344487 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3544295540932762282137485312000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-237860344484 : Int)-1) * 3544295540932762282137485312000 < (-766747105735607167387149199179 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3022032154300101670470571524095 rfl
  have hInt84 : (-766747105735607167387149199179 : Int) * 1099511627776 ≤ (-237860344484 : Int) * 3544295540932762282137485312000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 522263386632660611666913787904 rfl
  have hBridge85 : (rup ((q11EdgeS002G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P00AtanValue.hi))) = N3.frac (-237860344484) 1099511627776 := root129_rup_cert (-237860344484 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G031082P00.g.lo = N3.frac (-237860344487) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-237860344487 : Int) * 1099511627776 = (-237860344487 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P00AtanValue.lo))) = q11EdgeS002G031082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G031082P00.g.hi = N3.frac (-59465086121) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-237860344484 : Int) * 274877906944 = (-59465086121 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P00AtanValue.hi))) = q11EdgeS002G031082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G031082P00.l.lo = N3.frac (1679814206845) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1679814206845 : Int) * 2199023255552 = (1679814206845 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P00LogValue.lo) = q11EdgeS002G031082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G031082P00.l.hi = N3.frac (1679814206847) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1679814206847 : Int) * 2199023255552 = (1679814206847 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P00LogValue.hi) = q11EdgeS002G031082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G031082P00.a.lo = N3.frac (1627149048565) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1627149048565 : Int) * 1099511627776 = (1627149048565 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G031082P00AtanValue.lo = q11EdgeS002G031082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G031082P00.a.hi = N3.frac (1627149048567) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1627149048567 : Int) * 1099511627776 = (1627149048567 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G031082P00AtanValue.hi = q11EdgeS002G031082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G031082P00_exact : edge (q11EdgeS002G031082X - pinnedEdge 0) q11EdgeS002G031082Y = q11EdgeS002G031082P00 := by
  rw [q11EdgeS002G031082P00U_exact]
  exact q11EdgeS002G031082P00AtU_exact

end Li2Lean.P0.Q11Data
end
