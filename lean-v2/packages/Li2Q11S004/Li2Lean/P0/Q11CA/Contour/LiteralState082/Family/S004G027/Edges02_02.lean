/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G027.Coordinates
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
def q11EdgeS004G027082P02U : Rat := ((8827606864126517790101 : Rat) / 6083348409525503245000)
def q11EdgeS004G027082P02LogArgument : Rat := ((106332579919537070956165904457740040693590201 : Rat) / 37007127871676469940066328070505530025000000)
def q11EdgeS004G027082P02AtanArgument : Rat := ((8827606864126517790101 : Rat) / 5329722035150000000000)
theorem q11EdgeS004G027082P02U_exact : q11EdgeS004G027082X - pinnedEdge 2 = q11EdgeS004G027082P02U := by
  have hBridge1 : q11EdgeS004G027082X = N3.frac (11869281068889269412601) (6083348409525503245000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11869281068889269412601 : Int) * 32 - (16 : Int) * 6083348409525503245000) * (6083348409525503245000 : Int) = (8827606864126517790101 : Int) * 6083348409525503245000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G027082X - pinnedEdge 2) = N3.frac (8827606864126517790101) (6083348409525503245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G027082P02U = N3.frac (8827606864126517790101) (6083348409525503245000) := rfl
  have hInt9 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8827606864126517790101 : Int) * 6083348409525503245000 = (8827606864126517790101 : Int) * 6083348409525503245000 := rfl
  have hBridge12 : (q11EdgeS004G027082X - pinnedEdge 2) = q11EdgeS004G027082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G027082P02LogArgument_exact : q11EdgeS004G027082P02U ^ 2 + q11EdgeS004G027082Y ^ 2 = q11EdgeS004G027082P02LogArgument := by
  have hBridge1 : q11EdgeS004G027082P02U = N3.frac (8827606864126517790101) (6083348409525503245000) := rfl
  have hInt2 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8827606864126517790101 : Int) * (8827606864126517790101 : Int) * (37007127871676469940066328070505530025000000 : Int) = (77926642947573613120643404457740040693590201 : Int) * 6083348409525503245000 * 6083348409525503245000 := rfl
  have hBridge6 : (q11EdgeS004G027082P02U * q11EdgeS004G027082P02U) = N3.frac (77926642947573613120643404457740040693590201) (37007127871676469940066328070505530025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P02U ^ 2) = (q11EdgeS004G027082P02U * q11EdgeS004G027082P02U) := pow_two q11EdgeS004G027082P02U
  have hBridge8 : (q11EdgeS004G027082P02U ^ 2) = N3.frac (77926642947573613120643404457740040693590201) (37007127871676469940066328070505530025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082Y = N3.frac (1065944407030000000) (1216669681905100649) := rfl
  have hInt10 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1480285114867058797602653122820221201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1065944407030000000 : Int) * (1065944407030000000 : Int) * (1480285114867058797602653122820221201 : Int) = (1136237478878538313420900000000000000 : Int) * 1216669681905100649 * 1216669681905100649 := rfl
  have hBridge14 : (q11EdgeS004G027082Y * q11EdgeS004G027082Y) = N3.frac (1136237478878538313420900000000000000) (1480285114867058797602653122820221201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G027082Y ^ 2) = (q11EdgeS004G027082Y * q11EdgeS004G027082Y) := pow_two q11EdgeS004G027082Y
  have hBridge16 : (q11EdgeS004G027082Y ^ 2) = N3.frac (1136237478878538313420900000000000000) (1480285114867058797602653122820221201) := hBridge15.trans hBridge14
  have hInt17 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1480285114867058797602653122820221201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((77926642947573613120643404457740040693590201 : Int) * 1480285114867058797602653122820221201 + (1136237478878538313420900000000000000 : Int) * 37007127871676469940066328070505530025000000) * (37007127871676469940066328070505530025000000 : Int) = (106332579919537070956165904457740040693590201 : Int) * 37007127871676469940066328070505530025000000 * 1480285114867058797602653122820221201 := rfl
  have hBridge21 : ((q11EdgeS004G027082P02U ^ 2) + (q11EdgeS004G027082Y ^ 2)) = N3.frac (106332579919537070956165904457740040693590201) (37007127871676469940066328070505530025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G027082P02LogArgument = N3.frac (106332579919537070956165904457740040693590201) (37007127871676469940066328070505530025000000) := rfl
  have hInt23 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (106332579919537070956165904457740040693590201 : Int) * 37007127871676469940066328070505530025000000 = (106332579919537070956165904457740040693590201 : Int) * 37007127871676469940066328070505530025000000 := rfl
  have hBridge26 : ((q11EdgeS004G027082P02U ^ 2) + (q11EdgeS004G027082Y ^ 2)) = q11EdgeS004G027082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G027082P02AtanArgument_exact : q11EdgeS004G027082P02U / q11EdgeS004G027082Y = q11EdgeS004G027082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G027082P02U = N3.frac (8827606864126517790101) (6083348409525503245000) := rfl
  have hBridge2 : q11EdgeS004G027082Y = N3.frac (1065944407030000000) (1216669681905100649) := rfl
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1065944407030000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8827606864126517790101 : Int) * 1216669681905100649 * (5329722035150000000000 : Int) = (8827606864126517790101 : Int) * 6083348409525503245000 * (1065944407030000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G027082P02U / q11EdgeS004G027082Y) = N3.frac (8827606864126517790101) (5329722035150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G027082P02AtanArgument = N3.frac (8827606864126517790101) (5329722035150000000000) := rfl
  have hInt10 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8827606864126517790101 : Int) * 5329722035150000000000 = (8827606864126517790101 : Int) * 5329722035150000000000 := rfl
  have hBridge13 : (q11EdgeS004G027082P02U / q11EdgeS004G027082Y) = q11EdgeS004G027082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G027082P02LogK : Int := 2
def q11EdgeS004G027082P02LogDown : Rat := ((789806685609 : Rat) / 1099511627776)
def q11EdgeS004G027082P02LogUp : Rat := ((394903342805 : Rat) / 549755813888)
def q11EdgeS004G027082P02LogY : Rat := ((-309704942167 : Rat) / 1889318313385)
theorem q11EdgeS004G027082P02LogK_exact : logRed q11EdgeS004G027082P02LogArgument = q11EdgeS004G027082P02LogK := by
  have hBridge1 : q11EdgeS004G027082P02LogArgument = N3.frac (106332579919537070956165904457740040693590201) (37007127871676469940066328070505530025000000) := rfl
  have hInt2 : (37007127871676469940066328070505530025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (16966606707687842977644851995136934934449801 : Int) * 106332579919537070956165904457740040693590201 + (-48750150780799924435065887411897935815513572 : Int) * 37007127871676469940066328070505530025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G027082P02LogArgument.num = (106332579919537070956165904457740040693590201 : Int) ∧ q11EdgeS004G027082P02LogArgument.den = (37007127871676469940066328070505530025000000 : Nat) := N3.canonical hInt2 (16966606707687842977644851995136934934449801) (-48750150780799924435065887411897935815513572) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 106332579919537070956165904457740040693590201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (106332579919537070956165904457740040693590201 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 106332579919537070956165904457740040693590201 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 37007127871676469940066328070505530025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (37007127871676469940066328070505530025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 37007127871676469940066328070505530025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (148028511486705879760265312282022120100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (106332579919537070956165904457740040693590201 : Int) * 1 * (148028511486705879760265312282022120100000000 : Int) = (106332579919537070956165904457740040693590201 : Int) * 37007127871676469940066328070505530025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G027082P02LogArgument / pow2z (2 : Int)) = N3.frac (106332579919537070956165904457740040693590201) (148028511486705879760265312282022120100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (148028511486705879760265312282022120100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148028511486705879760265312282022120099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (106332579919537070956165904457740040693590201 : Int) * 3 ≤ (4 : Int) * 148028511486705879760265312282022120100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 273116306188212306172563535754868358319229397 rfl
  have hBridge42 : (q11EdgeS004G027082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (148028511486705879760265312282022120100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148028511486705879760265312282022120099999999 rfl
  have hInt45 : (2 : Int) * 148028511486705879760265312282022120100000000 ≤ (106332579919537070956165904457740040693590201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22940716785199453347967088809175881880770603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G027082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G027082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G027082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 106332579919537070956165904457740040693590201 : Int) - (Nat.log2 37007127871676469940066328070505530025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G027082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G027082P02LogDown_exact : rdn (q11EdgeS004G027082P02LogArgument / pow2z q11EdgeS004G027082P02LogK) = q11EdgeS004G027082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G027082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G027082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G027082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P02LogArgument = N3.frac (106332579919537070956165904457740040693590201) (37007127871676469940066328070505530025000000) := rfl
  have hInt10 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (148028511486705879760265312282022120100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (106332579919537070956165904457740040693590201 : Int) * 1 * (148028511486705879760265312282022120100000000 : Int) = (106332579919537070956165904457740040693590201 : Int) * 37007127871676469940066328070505530025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P02LogArgument / pow2z q11EdgeS004G027082P02LogK) = N3.frac (106332579919537070956165904457740040693590201) (148028511486705879760265312282022120100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (148028511486705879760265312282022120100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (789806685609 : Int) * 148028511486705879760265312282022120100000000 ≤ (106332579919537070956165904457740040693590201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2860032521564566285795792657502310093022976 rfl
  have hInt18 : (106332579919537070956165904457740040693590201 : Int) * 1099511627776 < ((789806685609 : Int)+1) * 148028511486705879760265312282022120100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145168478965141313474469519624519810006977023 rfl
  have hBridge19 : (rdn (q11EdgeS004G027082P02LogArgument / pow2z q11EdgeS004G027082P02LogK)) = N3.frac (789806685609) 1099511627776 := root129_rdn_cert (789806685609 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G027082P02LogDown = N3.frac (789806685609) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (789806685609 : Int) * 1099511627776 = (789806685609 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G027082P02LogArgument / pow2z q11EdgeS004G027082P02LogK)) = q11EdgeS004G027082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G027082P02LogUp_exact : rup (q11EdgeS004G027082P02LogArgument / pow2z q11EdgeS004G027082P02LogK) = q11EdgeS004G027082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G027082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G027082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G027082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P02LogArgument = N3.frac (106332579919537070956165904457740040693590201) (37007127871676469940066328070505530025000000) := rfl
  have hInt10 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (148028511486705879760265312282022120100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (106332579919537070956165904457740040693590201 : Int) * 1 * (148028511486705879760265312282022120100000000 : Int) = (106332579919537070956165904457740040693590201 : Int) * 37007127871676469940066328070505530025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P02LogArgument / pow2z q11EdgeS004G027082P02LogK) = N3.frac (106332579919537070956165904457740040693590201) (148028511486705879760265312282022120100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (148028511486705879760265312282022120100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((789806685610 : Int)-1) * 148028511486705879760265312282022120100000000 < (106332579919537070956165904457740040693590201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2860032521564566285795792657502310093022975 rfl
  have hInt18 : (106332579919537070956165904457740040693590201 : Int) * 1099511627776 ≤ (789806685610 : Int) * 148028511486705879760265312282022120100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145168478965141313474469519624519810006977024 rfl
  have hBridge19 : (rup (q11EdgeS004G027082P02LogArgument / pow2z q11EdgeS004G027082P02LogK)) = N3.frac (789806685610) 1099511627776 := root129_rup_cert (789806685610 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G027082P02LogUp = N3.frac (394903342805) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (789806685610 : Int) * 549755813888 = (394903342805 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G027082P02LogArgument / pow2z q11EdgeS004G027082P02LogK)) = q11EdgeS004G027082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G027082P02LogY_exact : logCoordinate q11EdgeS004G027082P02LogDown = q11EdgeS004G027082P02LogY := by
  have hBridge1 : q11EdgeS004G027082P02LogDown = N3.frac (789806685609) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((789806685609 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-309704942167 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G027082P02LogDown - (1 : Rat)) = N3.frac (-309704942167) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((789806685609 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1889318313385 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G027082P02LogDown + (1 : Rat)) = N3.frac (1889318313385) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-309704942167 : Int) * 1099511627776 * (1889318313385 : Int) = (-309704942167 : Int) * 1099511627776 * (1889318313385 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G027082P02LogDown - (1 : Rat)) / (q11EdgeS004G027082P02LogDown + (1 : Rat))) = N3.frac (-309704942167) (1889318313385) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G027082P02LogDown = ((q11EdgeS004G027082P02LogDown - (1 : Rat)) / (q11EdgeS004G027082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G027082P02LogDown = N3.frac (-309704942167) (1889318313385) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G027082P02LogY = N3.frac (-309704942167) (1889318313385) := rfl
  have hInt23 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-309704942167 : Int) * 1889318313385 = (-309704942167 : Int) * 1889318313385 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G027082P02LogDown = q11EdgeS004G027082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G027082P02LogH0 : Rat := ((405247765226602766385285835359183199385717760420276299655929209654142786317152186485961828854828491363315935126173683476503612 : Rat) / 401591560243612932317249960410348194080334680233507725547952819710048377495289323569233356284306807027416066667852692939453125)
def q11EdgeS004G027082P02LogH1 : Rat := ((38118365038433873859912235352185085014715348517574062562600838715251375296486261095415358200399605383 : Rat) / 112505643665660489837600041006881795447355403450516724756682085804397952250456559907992053166458203125)
def q11EdgeS004G027082P02LogH2 : Rat := ((6427253195254577948033669422570158600481750152461277243514726161383155823072 : Rat) / 31518391096033703058962523542623860302924931164007365669160889759719644953125)
def q11EdgeS004G027082P02LogH3 : Rat := ((1288351191610496028825228568366947468352556538723023 : Rat) / 8829859062312530447802472135141621498577188859383125)
def q11EdgeS004G027082P02LogH4 : Rat := ((40128014943035335103643476 : Rat) / 353382845239902165945664275)
def q11EdgeS004G027082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G027082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G027082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G027082P02LogP1 : Rat := ((95917151202664814655889 : Rat) / 3569523689291941070158225)
def q11EdgeS004G027082P02LogP2 : Rat := ((9200099894834864300544863603983840809482380321 : Rat) / 12741499368416349852528819819829179651626535150625)
def q11EdgeS004G027082P02LogP3 : Rat := ((882447372692496339182242718686231452659908506101498879723314240360369 : Rat) / 45481083832660466174549096021102251519372195041857670518269682192957640625)
def q11EdgeS004G027082P02LogP4 : Rat := ((84641838074940481162591365970836647961031212056585713272484835951835658497749330152088063041 : Rat) / 162345806155354242189899049071979502810036657215752849576741826557572802670211486158718691437890625)
def q11EdgeS004G027082P02LogP5 : Rat := ((8118603980705537873276512810142720550548500001196500438554933855209867071889148915974109338328945602947426953898449 : Rat) / 579497200928734390068181761053893497951420894997846645812341731183330992056694550604954338072592795133356517558228994140625)
def q11EdgeS004G027082P02LogP6 : Rat := ((778713365571889533741532612122408227999414091800853103136633468500602531316087004283858455083504054286135827443239509360799658838985816161 : Rat) / 2068528986593489239130171777438861801765765910505128129035739026607570327815213815823269244498384595906763381933701720909001629610713575566650390625)
theorem q11EdgeS004G027082P02LogH6_exact : hsum (q11EdgeS004G027082P02LogY ^ 2) 6 0 = q11EdgeS004G027082P02LogH6 := by
  have hBridge1 : q11EdgeS004G027082P02LogY = N3.frac (-309704942167) (1889318313385) := rfl
  have hInt2 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309704942167 : Int) * (-309704942167 : Int) * (3569523689291941070158225 : Int) = (95917151202664814655889 : Int) * 1889318313385 * 1889318313385 := rfl
  have hBridge6 : (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogY) = N3.frac (95917151202664814655889) (3569523689291941070158225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P02LogY ^ 2) = (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogY) := pow_two q11EdgeS004G027082P02LogY
  have hBridge8 : (q11EdgeS004G027082P02LogY ^ 2) = N3.frac (95917151202664814655889) (3569523689291941070158225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G027082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G027082P02LogH5_exact : hsum (q11EdgeS004G027082P02LogY ^ 2) 5 1 = q11EdgeS004G027082P02LogH5 := by
  have hBridge1 : q11EdgeS004G027082P02LogY = N3.frac (-309704942167) (1889318313385) := rfl
  have hInt2 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309704942167 : Int) * (-309704942167 : Int) * (3569523689291941070158225 : Int) = (95917151202664814655889 : Int) * 1889318313385 * 1889318313385 := rfl
  have hBridge6 : (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogY) = N3.frac (95917151202664814655889) (3569523689291941070158225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P02LogY ^ 2) = (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogY) := pow_two q11EdgeS004G027082P02LogY
  have hBridge8 : (q11EdgeS004G027082P02LogY ^ 2) = N3.frac (95917151202664814655889) (3569523689291941070158225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95917151202664814655889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3569523689291941070158225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G027082P02LogY ^ 2) * q11EdgeS004G027082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G027082P02LogY ^ 2) * q11EdgeS004G027082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G027082P02LogY ^ 2) * q11EdgeS004G027082P02LogH6)) = q11EdgeS004G027082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P02LogY ^ 2) 5 0 q11EdgeS004G027082P02LogH6 q11EdgeS004G027082P02LogH5 q11EdgeS004G027082P02LogH6_exact hBridge32
theorem q11EdgeS004G027082P02LogH4_exact : hsum (q11EdgeS004G027082P02LogY ^ 2) 4 2 = q11EdgeS004G027082P02LogH4 := by
  have hBridge1 : q11EdgeS004G027082P02LogY = N3.frac (-309704942167) (1889318313385) := rfl
  have hInt2 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309704942167 : Int) * (-309704942167 : Int) * (3569523689291941070158225 : Int) = (95917151202664814655889 : Int) * 1889318313385 * 1889318313385 := rfl
  have hBridge6 : (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogY) = N3.frac (95917151202664814655889) (3569523689291941070158225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P02LogY ^ 2) = (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogY) := pow_two q11EdgeS004G027082P02LogY
  have hBridge8 : (q11EdgeS004G027082P02LogY ^ 2) = N3.frac (95917151202664814655889) (3569523689291941070158225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P02LogH4 = N3.frac (40128014943035335103643476) (353382845239902165945664275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39264760582211351771740475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95917151202664814655889 : Int) * (1 : Int) * (39264760582211351771740475 : Int) = (95917151202664814655889 : Int) * 3569523689291941070158225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G027082P02LogY ^ 2) * q11EdgeS004G027082P02LogH5) = N3.frac (95917151202664814655889) (39264760582211351771740475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39264760582211351771740475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (353382845239902165945664275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39264760582211351771740475 + (95917151202664814655889 : Int) * 9) * (353382845239902165945664275 : Int) = (40128014943035335103643476 : Int) * 9 * 39264760582211351771740475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G027082P02LogY ^ 2) * q11EdgeS004G027082P02LogH5)) = N3.frac (40128014943035335103643476) (353382845239902165945664275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (353382845239902165945664275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (353382845239902165945664275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40128014943035335103643476 : Int) * 353382845239902165945664275 = (40128014943035335103643476 : Int) * 353382845239902165945664275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G027082P02LogY ^ 2) * q11EdgeS004G027082P02LogH5)) = q11EdgeS004G027082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P02LogY ^ 2) 4 1 q11EdgeS004G027082P02LogH5 q11EdgeS004G027082P02LogH4 q11EdgeS004G027082P02LogH5_exact hBridge32
theorem q11EdgeS004G027082P02LogH3_exact : hsum (q11EdgeS004G027082P02LogY ^ 2) 3 3 = q11EdgeS004G027082P02LogH3 := by
  have hBridge1 : q11EdgeS004G027082P02LogY = N3.frac (-309704942167) (1889318313385) := rfl
  have hInt2 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309704942167 : Int) * (-309704942167 : Int) * (3569523689291941070158225 : Int) = (95917151202664814655889 : Int) * 1889318313385 * 1889318313385 := rfl
  have hBridge6 : (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogY) = N3.frac (95917151202664814655889) (3569523689291941070158225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P02LogY ^ 2) = (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogY) := pow_two q11EdgeS004G027082P02LogY
  have hBridge8 : (q11EdgeS004G027082P02LogY ^ 2) = N3.frac (95917151202664814655889) (3569523689291941070158225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P02LogH3 = N3.frac (1288351191610496028825228568366947468352556538723023) (8829859062312530447802472135141621498577188859383125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P02LogH4 = N3.frac (40128014943035335103643476) (353382845239902165945664275) := rfl
  have hInt19 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (353382845239902165945664275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1261408437473218635400353162163088785511026979911875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95917151202664814655889 : Int) * (40128014943035335103643476 : Int) * (1261408437473218635400353162163088785511026979911875 : Int) = (3848964876753913346410772314836954691647079830164 : Int) * 3569523689291941070158225 * 353382845239902165945664275 := rfl
  have hBridge23 : ((q11EdgeS004G027082P02LogY ^ 2) * q11EdgeS004G027082P02LogH4) = N3.frac (3848964876753913346410772314836954691647079830164) (1261408437473218635400353162163088785511026979911875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1261408437473218635400353162163088785511026979911875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8829859062312530447802472135141621498577188859383125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1261408437473218635400353162163088785511026979911875 + (3848964876753913346410772314836954691647079830164 : Int) * 7) * (8829859062312530447802472135141621498577188859383125 : Int) = (1288351191610496028825228568366947468352556538723023 : Int) * 7 * 1261408437473218635400353162163088785511026979911875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G027082P02LogY ^ 2) * q11EdgeS004G027082P02LogH4)) = N3.frac (1288351191610496028825228568366947468352556538723023) (8829859062312530447802472135141621498577188859383125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8829859062312530447802472135141621498577188859383125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8829859062312530447802472135141621498577188859383125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1288351191610496028825228568366947468352556538723023 : Int) * 8829859062312530447802472135141621498577188859383125 = (1288351191610496028825228568366947468352556538723023 : Int) * 8829859062312530447802472135141621498577188859383125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G027082P02LogY ^ 2) * q11EdgeS004G027082P02LogH4)) = q11EdgeS004G027082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P02LogY ^ 2) 3 2 q11EdgeS004G027082P02LogH4 q11EdgeS004G027082P02LogH3 q11EdgeS004G027082P02LogH4_exact hBridge32
theorem q11EdgeS004G027082P02LogH2_exact : hsum (q11EdgeS004G027082P02LogY ^ 2) 2 4 = q11EdgeS004G027082P02LogH2 := by
  have hBridge1 : q11EdgeS004G027082P02LogY = N3.frac (-309704942167) (1889318313385) := rfl
  have hInt2 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309704942167 : Int) * (-309704942167 : Int) * (3569523689291941070158225 : Int) = (95917151202664814655889 : Int) * 1889318313385 * 1889318313385 := rfl
  have hBridge6 : (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogY) = N3.frac (95917151202664814655889) (3569523689291941070158225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P02LogY ^ 2) = (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogY) := pow_two q11EdgeS004G027082P02LogY
  have hBridge8 : (q11EdgeS004G027082P02LogY ^ 2) = N3.frac (95917151202664814655889) (3569523689291941070158225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P02LogH2 = N3.frac (6427253195254577948033669422570158600481750152461277243514726161383155823072) (31518391096033703058962523542623860302924931164007365669160889759719644953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P02LogH3 = N3.frac (1288351191610496028825228568366947468352556538723023) (8829859062312530447802472135141621498577188859383125) := rfl
  have hInt19 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8829859062312530447802472135141621498577188859383125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31518391096033703058962523542623860302924931164007365669160889759719644953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95917151202664814655889 : Int) * (1288351191610496028825228568366947468352556538723023 : Int) * (31518391096033703058962523542623860302924931164007365669160889759719644953125 : Int) = (123574976047837336241164714045386539896763919659804109682548209439226832447 : Int) * 3569523689291941070158225 * 8829859062312530447802472135141621498577188859383125 := rfl
  have hBridge23 : ((q11EdgeS004G027082P02LogY ^ 2) * q11EdgeS004G027082P02LogH3) = N3.frac (123574976047837336241164714045386539896763919659804109682548209439226832447) (31518391096033703058962523542623860302924931164007365669160889759719644953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31518391096033703058962523542623860302924931164007365669160889759719644953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31518391096033703058962523542623860302924931164007365669160889759719644953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31518391096033703058962523542623860302924931164007365669160889759719644953125 + (123574976047837336241164714045386539896763919659804109682548209439226832447 : Int) * 5) * (31518391096033703058962523542623860302924931164007365669160889759719644953125 : Int) = (6427253195254577948033669422570158600481750152461277243514726161383155823072 : Int) * 5 * 31518391096033703058962523542623860302924931164007365669160889759719644953125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G027082P02LogY ^ 2) * q11EdgeS004G027082P02LogH3)) = N3.frac (6427253195254577948033669422570158600481750152461277243514726161383155823072) (31518391096033703058962523542623860302924931164007365669160889759719644953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31518391096033703058962523542623860302924931164007365669160889759719644953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31518391096033703058962523542623860302924931164007365669160889759719644953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6427253195254577948033669422570158600481750152461277243514726161383155823072 : Int) * 31518391096033703058962523542623860302924931164007365669160889759719644953125 = (6427253195254577948033669422570158600481750152461277243514726161383155823072 : Int) * 31518391096033703058962523542623860302924931164007365669160889759719644953125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G027082P02LogY ^ 2) * q11EdgeS004G027082P02LogH3)) = q11EdgeS004G027082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P02LogY ^ 2) 2 3 q11EdgeS004G027082P02LogH3 q11EdgeS004G027082P02LogH2 q11EdgeS004G027082P02LogH3_exact hBridge32
theorem q11EdgeS004G027082P02LogH1_exact : hsum (q11EdgeS004G027082P02LogY ^ 2) 1 5 = q11EdgeS004G027082P02LogH1 := by
  have hBridge1 : q11EdgeS004G027082P02LogY = N3.frac (-309704942167) (1889318313385) := rfl
  have hInt2 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309704942167 : Int) * (-309704942167 : Int) * (3569523689291941070158225 : Int) = (95917151202664814655889 : Int) * 1889318313385 * 1889318313385 := rfl
  have hBridge6 : (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogY) = N3.frac (95917151202664814655889) (3569523689291941070158225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P02LogY ^ 2) = (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogY) := pow_two q11EdgeS004G027082P02LogY
  have hBridge8 : (q11EdgeS004G027082P02LogY ^ 2) = N3.frac (95917151202664814655889) (3569523689291941070158225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P02LogH1 = N3.frac (38118365038433873859912235352185085014715348517574062562600838715251375296486261095415358200399605383) (112505643665660489837600041006881795447355403450516724756682085804397952250456559907992053166458203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P02LogH2 = N3.frac (6427253195254577948033669422570158600481750152461277243514726161383155823072) (31518391096033703058962523542623860302924931164007365669160889759719644953125) := rfl
  have hInt19 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31518391096033703058962523542623860302924931164007365669160889759719644953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (112505643665660489837600041006881795447355403450516724756682085804397952250456559907992053166458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95917151202664814655889 : Int) * (6427253195254577948033669422570158600481750152461277243514726161383155823072 : Int) * (112505643665660489837600041006881795447355403450516724756682085804397952250456559907992053166458203125 : Int) = (616483816547043914045555016557819865596880700735154310373476780452057879667407792751340478246871008 : Int) * 3569523689291941070158225 * 31518391096033703058962523542623860302924931164007365669160889759719644953125 := rfl
  have hBridge23 : ((q11EdgeS004G027082P02LogY ^ 2) * q11EdgeS004G027082P02LogH2) = N3.frac (616483816547043914045555016557819865596880700735154310373476780452057879667407792751340478246871008) (112505643665660489837600041006881795447355403450516724756682085804397952250456559907992053166458203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (112505643665660489837600041006881795447355403450516724756682085804397952250456559907992053166458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (112505643665660489837600041006881795447355403450516724756682085804397952250456559907992053166458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 112505643665660489837600041006881795447355403450516724756682085804397952250456559907992053166458203125 + (616483816547043914045555016557819865596880700735154310373476780452057879667407792751340478246871008 : Int) * 3) * (112505643665660489837600041006881795447355403450516724756682085804397952250456559907992053166458203125 : Int) = (38118365038433873859912235352185085014715348517574062562600838715251375296486261095415358200399605383 : Int) * 3 * 112505643665660489837600041006881795447355403450516724756682085804397952250456559907992053166458203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G027082P02LogY ^ 2) * q11EdgeS004G027082P02LogH2)) = N3.frac (38118365038433873859912235352185085014715348517574062562600838715251375296486261095415358200399605383) (112505643665660489837600041006881795447355403450516724756682085804397952250456559907992053166458203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (112505643665660489837600041006881795447355403450516724756682085804397952250456559907992053166458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (112505643665660489837600041006881795447355403450516724756682085804397952250456559907992053166458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38118365038433873859912235352185085014715348517574062562600838715251375296486261095415358200399605383 : Int) * 112505643665660489837600041006881795447355403450516724756682085804397952250456559907992053166458203125 = (38118365038433873859912235352185085014715348517574062562600838715251375296486261095415358200399605383 : Int) * 112505643665660489837600041006881795447355403450516724756682085804397952250456559907992053166458203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G027082P02LogY ^ 2) * q11EdgeS004G027082P02LogH2)) = q11EdgeS004G027082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P02LogY ^ 2) 1 4 q11EdgeS004G027082P02LogH2 q11EdgeS004G027082P02LogH1 q11EdgeS004G027082P02LogH2_exact hBridge32
theorem q11EdgeS004G027082P02LogH0_exact : hsum (q11EdgeS004G027082P02LogY ^ 2) 0 6 = q11EdgeS004G027082P02LogH0 := by
  have hBridge1 : q11EdgeS004G027082P02LogY = N3.frac (-309704942167) (1889318313385) := rfl
  have hInt2 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309704942167 : Int) * (-309704942167 : Int) * (3569523689291941070158225 : Int) = (95917151202664814655889 : Int) * 1889318313385 * 1889318313385 := rfl
  have hBridge6 : (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogY) = N3.frac (95917151202664814655889) (3569523689291941070158225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P02LogY ^ 2) = (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogY) := pow_two q11EdgeS004G027082P02LogY
  have hBridge8 : (q11EdgeS004G027082P02LogY ^ 2) = N3.frac (95917151202664814655889) (3569523689291941070158225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P02LogH0 = N3.frac (405247765226602766385285835359183199385717760420276299655929209654142786317152186485961828854828491363315935126173683476503612) (401591560243612932317249960410348194080334680233507725547952819710048377495289323569233356284306807027416066667852692939453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P02LogH1 = N3.frac (38118365038433873859912235352185085014715348517574062562600838715251375296486261095415358200399605383) (112505643665660489837600041006881795447355403450516724756682085804397952250456559907992053166458203125) := rfl
  have hInt19 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (112505643665660489837600041006881795447355403450516724756682085804397952250456559907992053166458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (401591560243612932317249960410348194080334680233507725547952819710048377495289323569233356284306807027416066667852692939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95917151202664814655889 : Int) * (38118365038433873859912235352185085014715348517574062562600838715251375296486261095415358200399605383 : Int) * (401591560243612932317249960410348194080334680233507725547952819710048377495289323569233356284306807027416066667852692939453125 : Int) = (3656204982989834068035874948835005305383080186768574107976389944094408821862862916728472570521684335899868458320990537050487 : Int) * 3569523689291941070158225 * 112505643665660489837600041006881795447355403450516724756682085804397952250456559907992053166458203125 := rfl
  have hBridge23 : ((q11EdgeS004G027082P02LogY ^ 2) * q11EdgeS004G027082P02LogH1) = N3.frac (3656204982989834068035874948835005305383080186768574107976389944094408821862862916728472570521684335899868458320990537050487) (401591560243612932317249960410348194080334680233507725547952819710048377495289323569233356284306807027416066667852692939453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (401591560243612932317249960410348194080334680233507725547952819710048377495289323569233356284306807027416066667852692939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (401591560243612932317249960410348194080334680233507725547952819710048377495289323569233356284306807027416066667852692939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 401591560243612932317249960410348194080334680233507725547952819710048377495289323569233356284306807027416066667852692939453125 + (3656204982989834068035874948835005305383080186768574107976389944094408821862862916728472570521684335899868458320990537050487 : Int) * 1) * (401591560243612932317249960410348194080334680233507725547952819710048377495289323569233356284306807027416066667852692939453125 : Int) = (405247765226602766385285835359183199385717760420276299655929209654142786317152186485961828854828491363315935126173683476503612 : Int) * 1 * 401591560243612932317249960410348194080334680233507725547952819710048377495289323569233356284306807027416066667852692939453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G027082P02LogY ^ 2) * q11EdgeS004G027082P02LogH1)) = N3.frac (405247765226602766385285835359183199385717760420276299655929209654142786317152186485961828854828491363315935126173683476503612) (401591560243612932317249960410348194080334680233507725547952819710048377495289323569233356284306807027416066667852692939453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (401591560243612932317249960410348194080334680233507725547952819710048377495289323569233356284306807027416066667852692939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (401591560243612932317249960410348194080334680233507725547952819710048377495289323569233356284306807027416066667852692939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (405247765226602766385285835359183199385717760420276299655929209654142786317152186485961828854828491363315935126173683476503612 : Int) * 401591560243612932317249960410348194080334680233507725547952819710048377495289323569233356284306807027416066667852692939453125 = (405247765226602766385285835359183199385717760420276299655929209654142786317152186485961828854828491363315935126173683476503612 : Int) * 401591560243612932317249960410348194080334680233507725547952819710048377495289323569233356284306807027416066667852692939453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G027082P02LogY ^ 2) * q11EdgeS004G027082P02LogH1)) = q11EdgeS004G027082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P02LogY ^ 2) 0 5 q11EdgeS004G027082P02LogH1 q11EdgeS004G027082P02LogH0 q11EdgeS004G027082P02LogH1_exact hBridge32
theorem q11EdgeS004G027082P02LogP0_exact : (q11EdgeS004G027082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G027082P02LogP0 := by
  have hBridge1 : q11EdgeS004G027082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G027082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G027082P02LogP1_exact : (q11EdgeS004G027082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G027082P02LogP1 := by
  have hBridge1 : q11EdgeS004G027082P02LogP1 = N3.frac (95917151202664814655889) (3569523689291941070158225) := rfl
  have hBridge2 : q11EdgeS004G027082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G027082P02LogY = N3.frac (-309704942167) (1889318313385) := rfl
  have hInt4 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309704942167 : Int) * (-309704942167 : Int) * (3569523689291941070158225 : Int) = (95917151202664814655889 : Int) * 1889318313385 * 1889318313385 := rfl
  have hBridge8 : (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogY) = N3.frac (95917151202664814655889) (3569523689291941070158225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P02LogY ^ 2) = (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogY) := pow_two q11EdgeS004G027082P02LogY
  have hBridge10 : (q11EdgeS004G027082P02LogY ^ 2) = N3.frac (95917151202664814655889) (3569523689291941070158225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (95917151202664814655889 : Int) * (3569523689291941070158225 : Int) = (95917151202664814655889 : Int) * 1 * 3569523689291941070158225 := rfl
  have hBridge15 : (q11EdgeS004G027082P02LogP0 * (q11EdgeS004G027082P02LogY ^ 2)) = N3.frac (95917151202664814655889) (3569523689291941070158225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95917151202664814655889 : Int) * 3569523689291941070158225 = (95917151202664814655889 : Int) * 3569523689291941070158225 := rfl
  have hBridge19 : (q11EdgeS004G027082P02LogP0 * (q11EdgeS004G027082P02LogY ^ 2)) = q11EdgeS004G027082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P02LogY ^ 2) 0 q11EdgeS004G027082P02LogP0 q11EdgeS004G027082P02LogP1 q11EdgeS004G027082P02LogP0_exact hBridge19
theorem q11EdgeS004G027082P02LogP2_exact : (q11EdgeS004G027082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G027082P02LogP2 := by
  have hBridge1 : q11EdgeS004G027082P02LogP2 = N3.frac (9200099894834864300544863603983840809482380321) (12741499368416349852528819819829179651626535150625) := rfl
  have hBridge2 : q11EdgeS004G027082P02LogP1 = N3.frac (95917151202664814655889) (3569523689291941070158225) := rfl
  have hBridge3 : q11EdgeS004G027082P02LogY = N3.frac (-309704942167) (1889318313385) := rfl
  have hInt4 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309704942167 : Int) * (-309704942167 : Int) * (3569523689291941070158225 : Int) = (95917151202664814655889 : Int) * 1889318313385 * 1889318313385 := rfl
  have hBridge8 : (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogY) = N3.frac (95917151202664814655889) (3569523689291941070158225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P02LogY ^ 2) = (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogY) := pow_two q11EdgeS004G027082P02LogY
  have hBridge10 : (q11EdgeS004G027082P02LogY ^ 2) = N3.frac (95917151202664814655889) (3569523689291941070158225) := hBridge9.trans hBridge8
  have hInt11 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12741499368416349852528819819829179651626535150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95917151202664814655889 : Int) * (95917151202664814655889 : Int) * (12741499368416349852528819819829179651626535150625 : Int) = (9200099894834864300544863603983840809482380321 : Int) * 3569523689291941070158225 * 3569523689291941070158225 := rfl
  have hBridge15 : (q11EdgeS004G027082P02LogP1 * (q11EdgeS004G027082P02LogY ^ 2)) = N3.frac (9200099894834864300544863603983840809482380321) (12741499368416349852528819819829179651626535150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12741499368416349852528819819829179651626535150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12741499368416349852528819819829179651626535150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9200099894834864300544863603983840809482380321 : Int) * 12741499368416349852528819819829179651626535150625 = (9200099894834864300544863603983840809482380321 : Int) * 12741499368416349852528819819829179651626535150625 := rfl
  have hBridge19 : (q11EdgeS004G027082P02LogP1 * (q11EdgeS004G027082P02LogY ^ 2)) = q11EdgeS004G027082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P02LogY ^ 2) 1 q11EdgeS004G027082P02LogP1 q11EdgeS004G027082P02LogP2 q11EdgeS004G027082P02LogP1_exact hBridge19
theorem q11EdgeS004G027082P02LogP3_exact : (q11EdgeS004G027082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G027082P02LogP3 := by
  have hBridge1 : q11EdgeS004G027082P02LogP3 = N3.frac (882447372692496339182242718686231452659908506101498879723314240360369) (45481083832660466174549096021102251519372195041857670518269682192957640625) := rfl
  have hBridge2 : q11EdgeS004G027082P02LogP2 = N3.frac (9200099894834864300544863603983840809482380321) (12741499368416349852528819819829179651626535150625) := rfl
  have hBridge3 : q11EdgeS004G027082P02LogY = N3.frac (-309704942167) (1889318313385) := rfl
  have hInt4 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309704942167 : Int) * (-309704942167 : Int) * (3569523689291941070158225 : Int) = (95917151202664814655889 : Int) * 1889318313385 * 1889318313385 := rfl
  have hBridge8 : (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogY) = N3.frac (95917151202664814655889) (3569523689291941070158225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P02LogY ^ 2) = (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogY) := pow_two q11EdgeS004G027082P02LogY
  have hBridge10 : (q11EdgeS004G027082P02LogY ^ 2) = N3.frac (95917151202664814655889) (3569523689291941070158225) := hBridge9.trans hBridge8
  have hInt11 : (12741499368416349852528819819829179651626535150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45481083832660466174549096021102251519372195041857670518269682192957640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9200099894834864300544863603983840809482380321 : Int) * (95917151202664814655889 : Int) * (45481083832660466174549096021102251519372195041857670518269682192957640625 : Int) = (882447372692496339182242718686231452659908506101498879723314240360369 : Int) * 12741499368416349852528819819829179651626535150625 * 3569523689291941070158225 := rfl
  have hBridge15 : (q11EdgeS004G027082P02LogP2 * (q11EdgeS004G027082P02LogY ^ 2)) = N3.frac (882447372692496339182242718686231452659908506101498879723314240360369) (45481083832660466174549096021102251519372195041857670518269682192957640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45481083832660466174549096021102251519372195041857670518269682192957640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45481083832660466174549096021102251519372195041857670518269682192957640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (882447372692496339182242718686231452659908506101498879723314240360369 : Int) * 45481083832660466174549096021102251519372195041857670518269682192957640625 = (882447372692496339182242718686231452659908506101498879723314240360369 : Int) * 45481083832660466174549096021102251519372195041857670518269682192957640625 := rfl
  have hBridge19 : (q11EdgeS004G027082P02LogP2 * (q11EdgeS004G027082P02LogY ^ 2)) = q11EdgeS004G027082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P02LogY ^ 2) 2 q11EdgeS004G027082P02LogP2 q11EdgeS004G027082P02LogP3 q11EdgeS004G027082P02LogP2_exact hBridge19
theorem q11EdgeS004G027082P02LogP4_exact : (q11EdgeS004G027082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G027082P02LogP4 := by
  have hBridge1 : q11EdgeS004G027082P02LogP4 = N3.frac (84641838074940481162591365970836647961031212056585713272484835951835658497749330152088063041) (162345806155354242189899049071979502810036657215752849576741826557572802670211486158718691437890625) := rfl
  have hBridge2 : q11EdgeS004G027082P02LogP3 = N3.frac (882447372692496339182242718686231452659908506101498879723314240360369) (45481083832660466174549096021102251519372195041857670518269682192957640625) := rfl
  have hBridge3 : q11EdgeS004G027082P02LogY = N3.frac (-309704942167) (1889318313385) := rfl
  have hInt4 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309704942167 : Int) * (-309704942167 : Int) * (3569523689291941070158225 : Int) = (95917151202664814655889 : Int) * 1889318313385 * 1889318313385 := rfl
  have hBridge8 : (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogY) = N3.frac (95917151202664814655889) (3569523689291941070158225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P02LogY ^ 2) = (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogY) := pow_two q11EdgeS004G027082P02LogY
  have hBridge10 : (q11EdgeS004G027082P02LogY ^ 2) = N3.frac (95917151202664814655889) (3569523689291941070158225) := hBridge9.trans hBridge8
  have hInt11 : (45481083832660466174549096021102251519372195041857670518269682192957640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (162345806155354242189899049071979502810036657215752849576741826557572802670211486158718691437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (882447372692496339182242718686231452659908506101498879723314240360369 : Int) * (95917151202664814655889 : Int) * (162345806155354242189899049071979502810036657215752849576741826557572802670211486158718691437890625 : Int) = (84641838074940481162591365970836647961031212056585713272484835951835658497749330152088063041 : Int) * 45481083832660466174549096021102251519372195041857670518269682192957640625 * 3569523689291941070158225 := rfl
  have hBridge15 : (q11EdgeS004G027082P02LogP3 * (q11EdgeS004G027082P02LogY ^ 2)) = N3.frac (84641838074940481162591365970836647961031212056585713272484835951835658497749330152088063041) (162345806155354242189899049071979502810036657215752849576741826557572802670211486158718691437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (162345806155354242189899049071979502810036657215752849576741826557572802670211486158718691437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (162345806155354242189899049071979502810036657215752849576741826557572802670211486158718691437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84641838074940481162591365970836647961031212056585713272484835951835658497749330152088063041 : Int) * 162345806155354242189899049071979502810036657215752849576741826557572802670211486158718691437890625 = (84641838074940481162591365970836647961031212056585713272484835951835658497749330152088063041 : Int) * 162345806155354242189899049071979502810036657215752849576741826557572802670211486158718691437890625 := rfl
  have hBridge19 : (q11EdgeS004G027082P02LogP3 * (q11EdgeS004G027082P02LogY ^ 2)) = q11EdgeS004G027082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P02LogY ^ 2) 3 q11EdgeS004G027082P02LogP3 q11EdgeS004G027082P02LogP4 q11EdgeS004G027082P02LogP3_exact hBridge19
theorem q11EdgeS004G027082P02LogP5_exact : (q11EdgeS004G027082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G027082P02LogP5 := by
  have hBridge1 : q11EdgeS004G027082P02LogP5 = N3.frac (8118603980705537873276512810142720550548500001196500438554933855209867071889148915974109338328945602947426953898449) (579497200928734390068181761053893497951420894997846645812341731183330992056694550604954338072592795133356517558228994140625) := rfl
  have hBridge2 : q11EdgeS004G027082P02LogP4 = N3.frac (84641838074940481162591365970836647961031212056585713272484835951835658497749330152088063041) (162345806155354242189899049071979502810036657215752849576741826557572802670211486158718691437890625) := rfl
  have hBridge3 : q11EdgeS004G027082P02LogY = N3.frac (-309704942167) (1889318313385) := rfl
  have hInt4 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309704942167 : Int) * (-309704942167 : Int) * (3569523689291941070158225 : Int) = (95917151202664814655889 : Int) * 1889318313385 * 1889318313385 := rfl
  have hBridge8 : (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogY) = N3.frac (95917151202664814655889) (3569523689291941070158225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P02LogY ^ 2) = (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogY) := pow_two q11EdgeS004G027082P02LogY
  have hBridge10 : (q11EdgeS004G027082P02LogY ^ 2) = N3.frac (95917151202664814655889) (3569523689291941070158225) := hBridge9.trans hBridge8
  have hInt11 : (162345806155354242189899049071979502810036657215752849576741826557572802670211486158718691437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (579497200928734390068181761053893497951420894997846645812341731183330992056694550604954338072592795133356517558228994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84641838074940481162591365970836647961031212056585713272484835951835658497749330152088063041 : Int) * (95917151202664814655889 : Int) * (579497200928734390068181761053893497951420894997846645812341731183330992056694550604954338072592795133356517558228994140625 : Int) = (8118603980705537873276512810142720550548500001196500438554933855209867071889148915974109338328945602947426953898449 : Int) * 162345806155354242189899049071979502810036657215752849576741826557572802670211486158718691437890625 * 3569523689291941070158225 := rfl
  have hBridge15 : (q11EdgeS004G027082P02LogP4 * (q11EdgeS004G027082P02LogY ^ 2)) = N3.frac (8118603980705537873276512810142720550548500001196500438554933855209867071889148915974109338328945602947426953898449) (579497200928734390068181761053893497951420894997846645812341731183330992056694550604954338072592795133356517558228994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (579497200928734390068181761053893497951420894997846645812341731183330992056694550604954338072592795133356517558228994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (579497200928734390068181761053893497951420894997846645812341731183330992056694550604954338072592795133356517558228994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8118603980705537873276512810142720550548500001196500438554933855209867071889148915974109338328945602947426953898449 : Int) * 579497200928734390068181761053893497951420894997846645812341731183330992056694550604954338072592795133356517558228994140625 = (8118603980705537873276512810142720550548500001196500438554933855209867071889148915974109338328945602947426953898449 : Int) * 579497200928734390068181761053893497951420894997846645812341731183330992056694550604954338072592795133356517558228994140625 := rfl
  have hBridge19 : (q11EdgeS004G027082P02LogP4 * (q11EdgeS004G027082P02LogY ^ 2)) = q11EdgeS004G027082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P02LogY ^ 2) 4 q11EdgeS004G027082P02LogP4 q11EdgeS004G027082P02LogP5 q11EdgeS004G027082P02LogP4_exact hBridge19
theorem q11EdgeS004G027082P02LogP6_exact : (q11EdgeS004G027082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G027082P02LogP6 := by
  have hBridge1 : q11EdgeS004G027082P02LogP6 = N3.frac (778713365571889533741532612122408227999414091800853103136633468500602531316087004283858455083504054286135827443239509360799658838985816161) (2068528986593489239130171777438861801765765910505128129035739026607570327815213815823269244498384595906763381933701720909001629610713575566650390625) := rfl
  have hBridge2 : q11EdgeS004G027082P02LogP5 = N3.frac (8118603980705537873276512810142720550548500001196500438554933855209867071889148915974109338328945602947426953898449) (579497200928734390068181761053893497951420894997846645812341731183330992056694550604954338072592795133356517558228994140625) := rfl
  have hBridge3 : q11EdgeS004G027082P02LogY = N3.frac (-309704942167) (1889318313385) := rfl
  have hInt4 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309704942167 : Int) * (-309704942167 : Int) * (3569523689291941070158225 : Int) = (95917151202664814655889 : Int) * 1889318313385 * 1889318313385 := rfl
  have hBridge8 : (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogY) = N3.frac (95917151202664814655889) (3569523689291941070158225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P02LogY ^ 2) = (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogY) := pow_two q11EdgeS004G027082P02LogY
  have hBridge10 : (q11EdgeS004G027082P02LogY ^ 2) = N3.frac (95917151202664814655889) (3569523689291941070158225) := hBridge9.trans hBridge8
  have hInt11 : (579497200928734390068181761053893497951420894997846645812341731183330992056694550604954338072592795133356517558228994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2068528986593489239130171777438861801765765910505128129035739026607570327815213815823269244498384595906763381933701720909001629610713575566650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8118603980705537873276512810142720550548500001196500438554933855209867071889148915974109338328945602947426953898449 : Int) * (95917151202664814655889 : Int) * (2068528986593489239130171777438861801765765910505128129035739026607570327815213815823269244498384595906763381933701720909001629610713575566650390625 : Int) = (778713365571889533741532612122408227999414091800853103136633468500602531316087004283858455083504054286135827443239509360799658838985816161 : Int) * 579497200928734390068181761053893497951420894997846645812341731183330992056694550604954338072592795133356517558228994140625 * 3569523689291941070158225 := rfl
  have hBridge15 : (q11EdgeS004G027082P02LogP5 * (q11EdgeS004G027082P02LogY ^ 2)) = N3.frac (778713365571889533741532612122408227999414091800853103136633468500602531316087004283858455083504054286135827443239509360799658838985816161) (2068528986593489239130171777438861801765765910505128129035739026607570327815213815823269244498384595906763381933701720909001629610713575566650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2068528986593489239130171777438861801765765910505128129035739026607570327815213815823269244498384595906763381933701720909001629610713575566650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2068528986593489239130171777438861801765765910505128129035739026607570327815213815823269244498384595906763381933701720909001629610713575566650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (778713365571889533741532612122408227999414091800853103136633468500602531316087004283858455083504054286135827443239509360799658838985816161 : Int) * 2068528986593489239130171777438861801765765910505128129035739026607570327815213815823269244498384595906763381933701720909001629610713575566650390625 = (778713365571889533741532612122408227999414091800853103136633468500602531316087004283858455083504054286135827443239509360799658838985816161 : Int) * 2068528986593489239130171777438861801765765910505128129035739026607570327815213815823269244498384595906763381933701720909001629610713575566650390625 := rfl
  have hBridge19 : (q11EdgeS004G027082P02LogP5 * (q11EdgeS004G027082P02LogY ^ 2)) = q11EdgeS004G027082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P02LogY ^ 2) 5 q11EdgeS004G027082P02LogP5 q11EdgeS004G027082P02LogP6 q11EdgeS004G027082P02LogP5_exact hBridge19
def q11EdgeS004G027082P02LogPositive : QI := ⟨((1160491850309 : Rat) / 1099511627776), ((580245925295 : Rat) / 549755813888)⟩
theorem q11EdgeS004G027082P02LogPositive_exact : logPos q11EdgeS004G027082P02LogArgument q11EdgeS004G027082P02LogK = q11EdgeS004G027082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G027082P02LogArgument q11EdgeS004G027082P02LogK q11EdgeS004G027082P02LogDown q11EdgeS004G027082P02LogUp q11EdgeS004G027082P02LogY q11EdgeS004G027082P02LogH0 q11EdgeS004G027082P02LogP6 q11EdgeS004G027082P02LogPositive
    q11EdgeS004G027082P02LogDown_exact q11EdgeS004G027082P02LogUp_exact q11EdgeS004G027082P02LogY_exact q11EdgeS004G027082P02LogH0_exact q11EdgeS004G027082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P02LogDown = N3.frac (789806685609) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G027082P02LogUp = N3.frac (394903342805) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G027082P02LogY = N3.frac (-309704942167) (1889318313385) := rfl
  have hBridge7 : q11EdgeS004G027082P02LogH0 = N3.frac (405247765226602766385285835359183199385717760420276299655929209654142786317152186485961828854828491363315935126173683476503612) (401591560243612932317249960410348194080334680233507725547952819710048377495289323569233356284306807027416066667852692939453125) := rfl
  have hBridge8 : q11EdgeS004G027082P02LogP6 = N3.frac (778713365571889533741532612122408227999414091800853103136633468500602531316087004283858455083504054286135827443239509360799658838985816161) (2068528986593489239130171777438861801765765910505128129035739026607570327815213815823269244498384595906763381933701720909001629610713575566650390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (789806685609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 789806685608 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G027082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1889318313385 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1889318313384 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-309704942167 : Int) * 1 < (0 : Int) * 1889318313385 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309704942166 rfl
  have hBridge16 : q11EdgeS004G027082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G027082P02LogY) = N3.frac (309704942167) (1889318313385) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-309704942167) (1889318313385))
  have hInt18 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (401591560243612932317249960410348194080334680233507725547952819710048377495289323569233356284306807027416066667852692939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (758734289269113405004400854943937072540438559255094113994625696274143585306155815588421492972549327196912388531558166823997876049267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-309704942167 : Int) * (405247765226602766385285835359183199385717760420276299655929209654142786317152186485961828854828491363315935126173683476503612 : Int) * (758734289269113405004400854943937072540438559255094113994625696274143585306155815588421492972549327196912388531558166823997876049267578125 : Int) = (-125507235692811003413237161279680116438111748916746432999100317874582309708313856835772407162854209756379620673601144489087914657826607204 : Int) * 1889318313385 * 401591560243612932317249960410348194080334680233507725547952819710048377495289323569233356284306807027416066667852692939453125 := rfl
  have hBridge22 : (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogH0) = N3.frac (-125507235692811003413237161279680116438111748916746432999100317874582309708313856835772407162854209756379620673601144489087914657826607204) (758734289269113405004400854943937072540438559255094113994625696274143585306155815588421492972549327196912388531558166823997876049267578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (758734289269113405004400854943937072540438559255094113994625696274143585306155815588421492972549327196912388531558166823997876049267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (758734289269113405004400854943937072540438559255094113994625696274143585306155815588421492972549327196912388531558166823997876049267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-125507235692811003413237161279680116438111748916746432999100317874582309708313856835772407162854209756379620673601144489087914657826607204 : Int) * (758734289269113405004400854943937072540438559255094113994625696274143585306155815588421492972549327196912388531558166823997876049267578125 : Int) = (-251014471385622006826474322559360232876223497833492865998200635749164619416627713671544814325708419512759241347202288978175829315653214408 : Int) * 1 * 758734289269113405004400854943937072540438559255094113994625696274143585306155815588421492972549327196912388531558166823997876049267578125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogH0)) = N3.frac (-251014471385622006826474322559360232876223497833492865998200635749164619416627713671544814325708419512759241347202288978175829315653214408) (758734289269113405004400854943937072540438559255094113994625696274143585306155815588421492972549327196912388531558166823997876049267578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2068528986593489239130171777438861801765765910505128129035739026607570327815213815823269244498384595906763381933701720909001629610713575566650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3908109696138794365895563087016117974266199064868277530143123104137236410020611318454369074252431175095630967469259915237466947920329846715906661669576416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (309704942167 : Int) * (778713365571889533741532612122408227999414091800853103136633468500602531316087004283858455083504054286135827443239509360799658838985816161 : Int) * (3908109696138794365895563087016117974266199064868277530143123104137236410020611318454369074252431175095630967469259915237466947920329846715906661669576416015625 : Int) = (241171377849111976928333952763314883377323491411068039188193554661055723165902532058472664083250590288397724908215183721715913477601432559075798960887 : Int) * 1889318313385 * 2068528986593489239130171777438861801765765910505128129035739026607570327815213815823269244498384595906763381933701720909001629610713575566650390625 := rfl
  have hBridge32 : ((-q11EdgeS004G027082P02LogY) * q11EdgeS004G027082P02LogP6) = N3.frac (241171377849111976928333952763314883377323491411068039188193554661055723165902532058472664083250590288397724908215183721715913477601432559075798960887) (3908109696138794365895563087016117974266199064868277530143123104137236410020611318454369074252431175095630967469259915237466947920329846715906661669576416015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1889318313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-309704942167 : Int) * (-309704942167 : Int) * (3569523689291941070158225 : Int) = (95917151202664814655889 : Int) * 1889318313385 * 1889318313385 := rfl
  have hBridge37 : (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogY) = N3.frac (95917151202664814655889) (3569523689291941070158225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G027082P02LogY ^ 2) = (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogY) := pow_two q11EdgeS004G027082P02LogY
  have hBridge39 : (q11EdgeS004G027082P02LogY ^ 2) = N3.frac (95917151202664814655889) (3569523689291941070158225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3569523689291941070158225 - (95917151202664814655889 : Int) * 1) * (3569523689291941070158225 : Int) = (3473606538089276255502336 : Int) * 1 * 3569523689291941070158225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G027082P02LogY ^ 2)) = N3.frac (3473606538089276255502336) (3569523689291941070158225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3908109696138794365895563087016117974266199064868277530143123104137236410020611318454369074252431175095630967469259915237466947920329846715906661669576416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3569523689291941070158225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3803094354801893970207649939984747412556322212809504456099009021230328466678139767772926445627310790060922665288867520988635442419841338063143410073600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3473606538089276255502336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (241171377849111976928333952763314883377323491411068039188193554661055723165902532058472664083250590288397724908215183721715913477601432559075798960887 : Int) * 3569523689291941070158225 * (3803094354801893970207649939984747412556322212809504456099009021230328466678139767772926445627310790060922665288867520988635442419841338063143410073600000000000 : Int) = (241171377849111976928333952763314883377323491411068039188193554661055723165902532058472664083250590288397724908215183721715913477601432559075798960887 : Int) * 3908109696138794365895563087016117974266199064868277530143123104137236410020611318454369074252431175095630967469259915237466947920329846715906661669576416015625 * (3473606538089276255502336 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G027082P02LogY) * q11EdgeS004G027082P02LogP6) / ((1 : Rat) - (q11EdgeS004G027082P02LogY ^ 2))) = N3.frac (241171377849111976928333952763314883377323491411068039188193554661055723165902532058472664083250590288397724908215183721715913477601432559075798960887) (3803094354801893970207649939984747412556322212809504456099009021230328466678139767772926445627310790060922665288867520988635442419841338063143410073600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3803094354801893970207649939984747412556322212809504456099009021230328466678139767772926445627310790060922665288867520988635442419841338063143410073600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1901547177400946985103824969992373706278161106404752228049504510615164233339069883886463222813655395030461332644433760494317721209920669031571705036800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (241171377849111976928333952763314883377323491411068039188193554661055723165902532058472664083250590288397724908215183721715913477601432559075798960887 : Int) * (1901547177400946985103824969992373706278161106404752228049504510615164233339069883886463222813655395030461332644433760494317721209920669031571705036800000000000 : Int) = (241171377849111976928333952763314883377323491411068039188193554661055723165902532058472664083250590288397724908215183721715913477601432559075798960887 : Int) * 1 * 3803094354801893970207649939984747412556322212809504456099009021230328466678139767772926445627310790060922665288867520988635442419841338063143410073600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G027082P02LogY) * q11EdgeS004G027082P02LogP6) / ((1 : Rat) - (q11EdgeS004G027082P02LogY ^ 2)))) = N3.frac (241171377849111976928333952763314883377323491411068039188193554661055723165902532058472664083250590288397724908215183721715913477601432559075798960887) (1901547177400946985103824969992373706278161106404752228049504510615164233339069883886463222813655395030461332644433760494317721209920669031571705036800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G027082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G027082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G027082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G027082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((394903342805 : Int) * 1099511627776 - (789806685609 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G027082P02LogUp - q11EdgeS004G027082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (789806685609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (789806685609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (789806685609 : Int) = (1 : Int) * 1099511627776 * (789806685609 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G027082P02LogUp - q11EdgeS004G027082P02LogDown) / q11EdgeS004G027082P02LogDown) = N3.frac (1) (789806685609) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (758734289269113405004400854943937072540438559255094113994625696274143585306155815588421492972549327196912388531558166823997876049267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1901547177400946985103824969992373706278161106404752228049504510615164233339069883886463222813655395030461332644433760494317721209920669031571705036800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (29283826531974583570598904537882555076683681038633184311962369463473529193421676211851533631330293083469104522724279911612492906632778303086204257566720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-251014471385622006826474322559360232876223497833492865998200635749164619416627713671544814325708419512759241347202288978175829315653214408 : Int) * 1901547177400946985103824969992373706278161106404752228049504510615164233339069883886463222813655395030461332644433760494317721209920669031571705036800000000000 - (241171377849111976928333952763314883377323491411068039188193554661055723165902532058472664083250590288397724908215183721715913477601432559075798960887 : Int) * 758734289269113405004400854943937072540438559255094113994625696274143585306155815588421492972549327196912388531558166823997876049267578125) * (29283826531974583570598904537882555076683681038633184311962369463473529193421676211851533631330293083469104522724279911612492906632778303086204257566720000000000 : Int) = (-9688061214382040932113307082966725948210582414099065646390371006023474207071996173212445847776654002034792522982979779271377177905676124414020558744947916807183 : Int) * 758734289269113405004400854943937072540438559255094113994625696274143585306155815588421492972549327196912388531558166823997876049267578125 * 1901547177400946985103824969992373706278161106404752228049504510615164233339069883886463222813655395030461332644433760494317721209920669031571705036800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082P02LogY) * q11EdgeS004G027082P02LogP6) / ((1 : Rat) - (q11EdgeS004G027082P02LogY ^ 2))))) = N3.frac (-9688061214382040932113307082966725948210582414099065646390371006023474207071996173212445847776654002034792522982979779271377177905676124414020558744947916807183) (29283826531974583570598904537882555076683681038633184311962369463473529193421676211851533631330293083469104522724279911612492906632778303086204257566720000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G027082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (29283826531974583570598904537882555076683681038633184311962369463473529193421676211851533631330293083469104522724279911612492906632778303086204257566720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1429874342381571463408149635638796634603695363214510952732537571458668417647542783781813165592299466966264869273646480059203755206678628080381067264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-9688061214382040932113307082966725948210582414099065646390371006023474207071996173212445847776654002034792522982979779271377177905676124414020558744947916807183 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 29283826531974583570598904537882555076683681038633184311962369463473529193421676211851533631330293083469104522724279911612492906632778303086204257566720000000000) * (1429874342381571463408149635638796634603695363214510952732537571458668417647542783781813165592299466966264869273646480059203755206678628080381067264000000000000000000000 : Int) = (1509176873970086257415876005025181788472517456769406042819703659867071473165729386163206359252287181642962961084813807457609486810161158803670530974595753952467606828301 : Int) * 29283826531974583570598904537882555076683681038633184311962369463473529193421676211851533631330293083469104522724279911612492906632778303086204257566720000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082P02LogY) * q11EdgeS004G027082P02LogP6) / ((1 : Rat) - (q11EdgeS004G027082P02LogY ^ 2))))) + ((q11EdgeS004G027082P02LogK : Rat) * L2.lo)) = N3.frac (1509176873970086257415876005025181788472517456769406042819703659867071473165729386163206359252287181642962961084813807457609486810161158803670530974595753952467606828301) (1429874342381571463408149635638796634603695363214510952732537571458668417647542783781813165592299466966264869273646480059203755206678628080381067264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (758734289269113405004400854943937072540438559255094113994625696274143585306155815588421492972549327196912388531558166823997876049267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1901547177400946985103824969992373706278161106404752228049504510615164233339069883886463222813655395030461332644433760494317721209920669031571705036800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (146419132659872917852994522689412775383418405193165921559811847317367645967108381059257668156651465417345522613621399558062464533163891515431021287833600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-251014471385622006826474322559360232876223497833492865998200635749164619416627713671544814325708419512759241347202288978175829315653214408 : Int) * 1901547177400946985103824969992373706278161106404752228049504510615164233339069883886463222813655395030461332644433760494317721209920669031571705036800000000000 + (241171377849111976928333952763314883377323491411068039188193554661055723165902532058472664083250590288397724908215183721715913477601432559075798960887 : Int) * 758734289269113405004400854943937072540438559255094113994625696274143585306155815588421492972549327196912388531558166823997876049267578125) * (146419132659872917852994522689412775383418405193165921559811847317367645967108381059257668156651465417345522613621399558062464533163891515431021287833600000000000 : Int) = (-48440306034769812471803290967870201015502420030387510554647376995135563617557399498513239301878479741353371710501649260491747596384129946519482179627066544059317 : Int) * 758734289269113405004400854943937072540438559255094113994625696274143585306155815588421492972549327196912388531558166823997876049267578125 * 1901547177400946985103824969992373706278161106404752228049504510615164233339069883886463222813655395030461332644433760494317721209920669031571705036800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082P02LogY) * q11EdgeS004G027082P02LogP6) / ((1 : Rat) - (q11EdgeS004G027082P02LogY ^ 2))))) = N3.frac (-48440306034769812471803290967870201015502420030387510554647376995135563617557399498513239301878479741353371710501649260491747596384129946519482179627066544059317) (146419132659872917852994522689412775383418405193165921559811847317367645967108381059257668156651465417345522613621399558062464533163891515431021287833600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (146419132659872917852994522689412775383418405193165921559811847317367645967108381059257668156651465417345522613621399558062464533163891515431021287833600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (789806685609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (48806377553290972617664840896470925127806135064388640519937282439122548655702793686419222718883821805781840871207133186020821511054630505143673762611200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-48440306034769812471803290967870201015502420030387510554647376995135563617557399498513239301878479741353371710501649260491747596384129946519482179627066544059317 : Int) * 789806685609 + (1 : Int) * 146419132659872917852994522689412775383418405193165921559811847317367645967108381059257668156651465417345522613621399558062464533163891515431021287833600000000000) * (48806377553290972617664840896470925127806135064388640519937282439122548655702793686419222718883821805781840871207133186020821511054630505143673762611200000000000 : Int) = (-16146768678194808811086745187122901766022064876214277607706793460652720657628301981591796797210551455192114136416791918860538556250244762558723920705555514686439 : Int) * 146419132659872917852994522689412775383418405193165921559811847317367645967108381059257668156651465417345522613621399558062464533163891515431021287833600000000000 * 789806685609 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082P02LogY) * q11EdgeS004G027082P02LogP6) / ((1 : Rat) - (q11EdgeS004G027082P02LogY ^ 2))))) + ((q11EdgeS004G027082P02LogUp - q11EdgeS004G027082P02LogDown) / q11EdgeS004G027082P02LogDown)) = N3.frac (-16146768678194808811086745187122901766022064876214277607706793460652720657628301981591796797210551455192114136416791918860538556250244762558723920705555514686439) (48806377553290972617664840896470925127806135064388640519937282439122548655702793686419222718883821805781840871207133186020821511054630505143673762611200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G027082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (48806377553290972617664840896470925127806135064388640519937282439122548655702793686419222718883821805781840871207133186020821511054630505143673762611200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (476624780793857154469383211879598878201231787738170317577512523819556139215847594593937721864099822322088289757882160019734585068892876026793689088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-16146768678194808811086745187122901766022064876214277607706793460652720657628301981591796797210551455192114136416791918860538556250244762558723920705555514686439 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 48806377553290972617664840896470925127806135064388640519937282439122548655702793686419222718883821805781840871207133186020821511054630505143673762611200000000000) * (476624780793857154469383211879598878201231787738170317577512523819556139215847594593937721864099822322088289757882160019734585068892876026793689088000000000000000000000 : Int) = (503058958111531936806591279405479444720958639519591470521926973401476757023975871611438493901757942079933407412313671726136629932830051416034890405185566496549944602193 : Int) * 48806377553290972617664840896470925127806135064388640519937282439122548655702793686419222718883821805781840871207133186020821511054630505143673762611200000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082P02LogY) * q11EdgeS004G027082P02LogP6) / ((1 : Rat) - (q11EdgeS004G027082P02LogY ^ 2))))) + ((q11EdgeS004G027082P02LogUp - q11EdgeS004G027082P02LogDown) / q11EdgeS004G027082P02LogDown)) + ((q11EdgeS004G027082P02LogK : Rat) * L2.hi)) = N3.frac (503058958111531936806591279405479444720958639519591470521926973401476757023975871611438493901757942079933407412313671726136629932830051416034890405185566496549944602193) (476624780793857154469383211879598878201231787738170317577512523819556139215847594593937721864099822322088289757882160019734585068892876026793689088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1429874342381571463408149635638796634603695363214510952732537571458668417647542783781813165592299466966264869273646480059203755206678628080381067264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1160491850309 : Int) * 1429874342381571463408149635638796634603695363214510952732537571458668417647542783781813165592299466966264869273646480059203755206678628080381067264000000000000000000000 ≤ (1509176873970086257415876005025181788472517456769406042819703659867071473165729386163206359252287181642962961084813807457609486810161158803670530974595753952467606828301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 990299148821119737806308436323972547333718802254162055456979129487307040427238179732694997558450372082567736146217215340723797787148784468456947279644115696405054488576 rfl
  have hInt115 : (1509176873970086257415876005025181788472517456769406042819703659867071473165729386163206359252287181642962961084813807457609486810161158803670530974595753952467606828301 : Int) * 1099511627776 < ((1160491850309 : Int)+1) * 1429874342381571463408149635638796634603695363214510952732537571458668417647542783781813165592299466966264869273646480059203755206678628080381067264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 439575193560451725601841199314824087269976560960348897275558441971361377220304604049118168033849094883697133127429264718479957419529843611924119984355884303594945511423 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082P02LogY) * q11EdgeS004G027082P02LogP6) / ((1 : Rat) - (q11EdgeS004G027082P02LogY ^ 2))))) + ((q11EdgeS004G027082P02LogK : Rat) * L2.lo))) = N3.frac (1160491850309) 1099511627776 := root129_rdn_cert (1160491850309 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (476624780793857154469383211879598878201231787738170317577512523819556139215847594593937721864099822322088289757882160019734585068892876026793689088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1160491850590 : Int)-1) * 476624780793857154469383211879598878201231787738170317577512523819556139215847594593937721864099822322088289757882160019734585068892876026793689088000000000000000000000 < (503058958111531936806591279405479444720958639519591470521926973401476757023975871611438493901757942079933407412313671726136629932830051416034890405185566496549944602193 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 469325081732989009480738580093954949754309957692102606178117970486261688338107764143754755057177297424466555213376274019353617081934339175930737130319077639850209312767 rfl
  have hInt119 : (503058958111531936806591279405479444720958639519591470521926973401476757023975871611438493901757942079933407412313671726136629932830051416034890405185566496549944602193 : Int) * 1099511627776 ≤ (1160491850590 : Int) * 476624780793857154469383211879598878201231787738170317577512523819556139215847594593937721864099822322088289757882160019734585068892876026793689088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7299699060868144988644631785643928446921830046067711399394553333294450877739830450182966806922524897621734544505886000380967986958536850862951957680922360149790687232 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082P02LogY) * q11EdgeS004G027082P02LogP6) / ((1 : Rat) - (q11EdgeS004G027082P02LogY ^ 2))))) + ((q11EdgeS004G027082P02LogUp - q11EdgeS004G027082P02LogDown) / q11EdgeS004G027082P02LogDown)) + ((q11EdgeS004G027082P02LogK : Rat) * L2.hi))) = N3.frac (1160491850590) 1099511627776 := root129_rup_cert (1160491850590 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G027082P02LogPositive.lo = N3.frac (1160491850309) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G027082P02LogPositive.hi = N3.frac (580245925295) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1160491850309 : Int) * 1099511627776 = (1160491850309 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082P02LogY) * q11EdgeS004G027082P02LogP6) / ((1 : Rat) - (q11EdgeS004G027082P02LogY ^ 2))))) + ((q11EdgeS004G027082P02LogK : Rat) * L2.lo))) = q11EdgeS004G027082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1160491850590 : Int) * 549755813888 = (580245925295 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G027082P02LogY * q11EdgeS004G027082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082P02LogY) * q11EdgeS004G027082P02LogP6) / ((1 : Rat) - (q11EdgeS004G027082P02LogY ^ 2))))) + ((q11EdgeS004G027082P02LogUp - q11EdgeS004G027082P02LogDown) / q11EdgeS004G027082P02LogDown)) + ((q11EdgeS004G027082P02LogK : Rat) * L2.hi))) = q11EdgeS004G027082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G027082P02LogValue : QI := ⟨((1160491850309 : Rat) / 1099511627776), ((580245925295 : Rat) / 549755813888)⟩
theorem q11EdgeS004G027082P02LogValue_exact : logI q11EdgeS004G027082P02LogArgument = q11EdgeS004G027082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G027082P02LogArgument q11EdgeS004G027082P02LogK q11EdgeS004G027082P02LogPositive q11EdgeS004G027082P02LogValue q11EdgeS004G027082P02LogK_exact q11EdgeS004G027082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P02LogArgument = N3.frac (106332579919537070956165904457740040693590201) (37007127871676469940066328070505530025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37007127871676469940066328070505530025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37007127871676469940066328070505530024999999 rfl
  have hInt7 : (0 : Int) * 37007127871676469940066328070505530025000000 < (106332579919537070956165904457740040693590201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106332579919537070956165904457740040693590200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G027082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082P02LogPositive.lo = N3.frac (1160491850309) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G027082P02LogPositive.hi = N3.frac (580245925295) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G027082P02LogValue.lo = N3.frac (1160491850309) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G027082P02LogValue.hi = N3.frac (580245925295) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1160491850309 : Int) * 1099511627776 = (1160491850309 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G027082P02LogPositive.lo = q11EdgeS004G027082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (580245925295 : Int) * 549755813888 = (580245925295 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G027082P02LogPositive.hi = q11EdgeS004G027082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G027082P02AtanMagnitude : Rat := ((8827606864126517790101 : Rat) / 5329722035150000000000)
def q11EdgeS004G027082P02AtanReduced : Rat := ((5329722035150000000000 : Rat) / 8827606864126517790101)
def q11EdgeS004G027082P02AtanRatio : Rat := ((1831837206173482209899 : Rat) / 22984935763403035580202)
def q11EdgeS004G027082P02AtanDown : Rat := ((43814051279 : Rat) / 549755813888)
def q11EdgeS004G027082P02AtanUp : Rat := ((87628102559 : Rat) / 1099511627776)
def q11EdgeS004G027082P02AtanIndex : Nat := 2
theorem q11EdgeS004G027082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G027082P02AtanArgument = q11EdgeS004G027082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G027082P02AtanArgument = N3.frac (8827606864126517790101) (5329722035150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt5 : (0 : Int) * 5329722035150000000000 ≤ (8827606864126517790101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8827606864126517790101 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G027082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G027082P02AtanMagnitude = N3.frac (8827606864126517790101) (5329722035150000000000) := rfl
  have hInt8 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8827606864126517790101 : Int) * 5329722035150000000000 = (8827606864126517790101 : Int) * 5329722035150000000000 := rfl
  have hBridge11 : q11EdgeS004G027082P02AtanArgument = q11EdgeS004G027082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G027082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G027082P02AtanMagnitude = q11EdgeS004G027082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G027082P02AtanMagnitude = N3.frac (8827606864126517790101) (5329722035150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt5 : (1 : Int) * 5329722035150000000000 < (8827606864126517790101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3497884828976517790100 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G027082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8827606864126517790101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8827606864126517790101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5329722035150000000000 * (8827606864126517790101 : Int) = (5329722035150000000000 : Int) * 1 * (8827606864126517790101 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G027082P02AtanMagnitude) = N3.frac (5329722035150000000000) (8827606864126517790101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G027082P02AtanReduced = N3.frac (5329722035150000000000) (8827606864126517790101) := rfl
  have hInt14 : (8827606864126517790101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8827606864126517790101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5329722035150000000000 : Int) * 8827606864126517790101 = (5329722035150000000000 : Int) * 8827606864126517790101 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G027082P02AtanMagnitude) = q11EdgeS004G027082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G027082P02AtanIndex_exact : atIdx q11EdgeS004G027082P02AtanReduced = q11EdgeS004G027082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G027082P02AtanReduced = N3.frac (5329722035150000000000) (8827606864126517790101) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8827606864126517790101 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8827606864126517790100 rfl
  have hInt12 : (1 : Int) * 8827606864126517790101 ≤ (5329722035150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33810169417073482209899 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G027082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (8827606864126517790101 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8827606864126517790100 rfl
  have hInt24 : (3 : Int) * 8827606864126517790101 ≤ (5329722035150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16154955688820446629697 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G027082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8827606864126517790101 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8827606864126517790100 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (5329722035150000000000 : Int) * 8 < (5 : Int) * 8827606864126517790101 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1500258039432588950504 rfl
  have hBridge37 : q11EdgeS004G027082P02AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G027082P02AtanIndex]
theorem q11EdgeS004G027082P02AtanRatio_exact : (q11EdgeS004G027082P02AtanReduced - (q11EdgeS004G027082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G027082P02AtanReduced * ((q11EdgeS004G027082P02AtanIndex : Rat) / 4)) = q11EdgeS004G027082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G027082P02AtanReduced = N3.frac (5329722035150000000000) (8827606864126517790101) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G027082P02AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G027082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G027082P02AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G027082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8827606864126517790101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17655213728253035580202 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5329722035150000000000 : Int) * 2 - (1 : Int) * 8827606864126517790101) * (17655213728253035580202 : Int) = (1831837206173482209899 : Int) * 8827606864126517790101 * 2 := rfl
  have hBridge16 : (q11EdgeS004G027082P02AtanReduced - ((q11EdgeS004G027082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1831837206173482209899) (17655213728253035580202) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8827606864126517790101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8827606864126517790101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5329722035150000000000 : Int) * (1 : Int) * (8827606864126517790101 : Int) = (2664861017575000000000 : Int) * 8827606864126517790101 * 2 := rfl
  have hBridge22 : (q11EdgeS004G027082P02AtanReduced * ((q11EdgeS004G027082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (2664861017575000000000) (8827606864126517790101) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8827606864126517790101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8827606864126517790101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8827606864126517790101 + (2664861017575000000000 : Int) * 1) * (8827606864126517790101 : Int) = (11492467881701517790101 : Int) * 1 * 8827606864126517790101 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G027082P02AtanReduced * ((q11EdgeS004G027082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11492467881701517790101) (8827606864126517790101) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (17655213728253035580202 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8827606864126517790101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22984935763403035580202 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11492467881701517790101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1831837206173482209899 : Int) * 8827606864126517790101 * (22984935763403035580202 : Int) = (1831837206173482209899 : Int) * 17655213728253035580202 * (11492467881701517790101 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G027082P02AtanReduced - ((q11EdgeS004G027082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G027082P02AtanReduced * ((q11EdgeS004G027082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1831837206173482209899) (22984935763403035580202) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G027082P02AtanRatio = N3.frac (1831837206173482209899) (22984935763403035580202) := rfl
  have hInt35 : (22984935763403035580202 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (22984935763403035580202 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1831837206173482209899 : Int) * 22984935763403035580202 = (1831837206173482209899 : Int) * 22984935763403035580202 := rfl
  have hBridge38 : ((q11EdgeS004G027082P02AtanReduced - ((q11EdgeS004G027082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G027082P02AtanReduced * ((q11EdgeS004G027082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G027082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G027082P02AtanDown_exact : rdn q11EdgeS004G027082P02AtanRatio = q11EdgeS004G027082P02AtanDown := by
  have hBridge1 : q11EdgeS004G027082P02AtanRatio = N3.frac (1831837206173482209899) (22984935763403035580202) := rfl
  have hInt2 : 0 < (22984935763403035580202 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (87628102558 : Int) * 22984935763403035580202 ≤ (1831837206173482209899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15922315941763300197908 rfl
  have hInt4 : (1831837206173482209899 : Int) * 1099511627776 < ((87628102558 : Int)+1) * 22984935763403035580202 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7062619821639735382293 rfl
  have hBridge5 : (rdn q11EdgeS004G027082P02AtanRatio) = N3.frac (87628102558) 1099511627776 := root129_rdn_cert (87628102558 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G027082P02AtanDown = N3.frac (43814051279) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87628102558 : Int) * 549755813888 = (43814051279 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G027082P02AtanRatio) = q11EdgeS004G027082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G027082P02AtanUp_exact : rup q11EdgeS004G027082P02AtanRatio = q11EdgeS004G027082P02AtanUp := by
  have hBridge1 : q11EdgeS004G027082P02AtanRatio = N3.frac (1831837206173482209899) (22984935763403035580202) := rfl
  have hInt2 : 0 < (22984935763403035580202 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((87628102559 : Int)-1) * 22984935763403035580202 < (1831837206173482209899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15922315941763300197907 rfl
  have hInt4 : (1831837206173482209899 : Int) * 1099511627776 ≤ (87628102559 : Int) * 22984935763403035580202 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7062619821639735382294 rfl
  have hBridge5 : (rup q11EdgeS004G027082P02AtanRatio) = N3.frac (87628102559) 1099511627776 := root129_rup_cert (87628102559 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G027082P02AtanUp = N3.frac (87628102559) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87628102559 : Int) * 1099511627776 = (87628102559 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G027082P02AtanRatio) = q11EdgeS004G027082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G027082P02AtanH0 : Rat := ((8719359260543159838407748102453712447963170942148311960004669509334738882142276813997535861250684133092125402359070014757 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G027082P02AtanH1 : Rat := ((9600412107202806151722123121467567795813802199157472931048391850983792180623054294028550447242683 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G027082P02AtanH2 : Rat := ((19045269118686882598690853929849215429654161072249749955889351013639682917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G027082P02AtanH3 : Rat := ((8998599300675898706574972120398756421089749938559 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G027082P02AtanH4 : Rat := ((3307268964134920656619415 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G027082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G027082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G027082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G027082P02AtanP1 : Rat := ((1919671089478841535841 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G027082P02AtanP2 : Rat := ((3685137091780882426361939218144567687577281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G027082P02AtanP3 : Rat := ((7074251135857896221608180085928788373609126314819496090418828321 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G027082P02AtanP4 : Rat := ((13580235385219259867802694170745082596891822750883357455127890615703958327171347352961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G027082P02AtanP5 : Rat := ((26069585257322971863139478621520101352847466637377311616828558835781334567029973181421699372190135158975201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G027082P02AtanP6 : Rat := ((50045029133186734864583744923381848998539740416516734678617389977394764708679937262137883322115860530950822031056946942471679041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G027082P02AtanH6_exact : hsum (-q11EdgeS004G027082P02AtanDown ^ 2) 6 0 = q11EdgeS004G027082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G027082P02AtanDown = N3.frac (43814051279) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43814051279 : Int) * (43814051279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1919671089478841535841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanDown) = N3.frac (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P02AtanDown ^ 2) = (q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanDown) := pow_two q11EdgeS004G027082P02AtanDown
  have hBridge8 : (q11EdgeS004G027082P02AtanDown ^ 2) = N3.frac (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P02AtanDown ^ 2)) = N3.frac (-1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G027082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G027082P02AtanH5_exact : hsum (-q11EdgeS004G027082P02AtanDown ^ 2) 5 1 = q11EdgeS004G027082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G027082P02AtanDown = N3.frac (43814051279) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43814051279 : Int) * (43814051279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1919671089478841535841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanDown) = N3.frac (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P02AtanDown ^ 2) = (q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanDown) := pow_two q11EdgeS004G027082P02AtanDown
  have hBridge8 : (q11EdgeS004G027082P02AtanDown ^ 2) = N3.frac (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P02AtanDown ^ 2)) = N3.frac (-1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1919671089478841535841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P02AtanDown ^ 2)) * q11EdgeS004G027082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G027082P02AtanDown ^ 2)) * q11EdgeS004G027082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G027082P02AtanDown ^ 2)) * q11EdgeS004G027082P02AtanH6)) = q11EdgeS004G027082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P02AtanDown ^ 2) 5 0 q11EdgeS004G027082P02AtanH6 q11EdgeS004G027082P02AtanH5 q11EdgeS004G027082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d03d11052c4939f4 : q11EdgeS004G027082P02AtanH4 = N3.frac (3307268964134920656619415) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G027082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P02AtanH4_exact : hsum (-q11EdgeS004G027082P02AtanDown ^ 2) 4 2 = q11EdgeS004G027082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G027082P02AtanDown = N3.frac (43814051279) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43814051279 : Int) * (43814051279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1919671089478841535841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanDown) = N3.frac (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P02AtanDown ^ 2) = (q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanDown) := pow_two q11EdgeS004G027082P02AtanDown
  have hBridge8 : (q11EdgeS004G027082P02AtanDown ^ 2) = N3.frac (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P02AtanDown ^ 2)) = N3.frac (-1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P02AtanH4 = N3.frac (3307268964134920656619415) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d03d11052c4939f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1919671089478841535841 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1919671089478841535841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P02AtanDown ^ 2)) * q11EdgeS004G027082P02AtanH5) = N3.frac (-1919671089478841535841) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1919671089478841535841 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3307268964134920656619415 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G027082P02AtanDown ^ 2)) * q11EdgeS004G027082P02AtanH5)) = N3.frac (3307268964134920656619415) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3307268964134920656619415 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3307268964134920656619415 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G027082P02AtanDown ^ 2)) * q11EdgeS004G027082P02AtanH5)) = q11EdgeS004G027082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P02AtanDown ^ 2) 4 1 q11EdgeS004G027082P02AtanH5 q11EdgeS004G027082P02AtanH4 q11EdgeS004G027082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e716240237255810 : q11EdgeS004G027082P02AtanH3 = N3.frac (8998599300675898706574972120398756421089749938559) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G027082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P02AtanH3_exact : hsum (-q11EdgeS004G027082P02AtanDown ^ 2) 3 3 = q11EdgeS004G027082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G027082P02AtanDown = N3.frac (43814051279) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43814051279 : Int) * (43814051279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1919671089478841535841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanDown) = N3.frac (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P02AtanDown ^ 2) = (q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanDown) := pow_two q11EdgeS004G027082P02AtanDown
  have hBridge8 : (q11EdgeS004G027082P02AtanDown ^ 2) = N3.frac (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P02AtanDown ^ 2)) = N3.frac (-1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P02AtanH3 = N3.frac (8998599300675898706574972120398756421089749938559) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e716240237255810
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P02AtanH4 = N3.frac (3307268964134920656619415) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d03d11052c4939f4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1919671089478841535841 : Int) * (3307268964134920656619415 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6348868615580442830046826004749251861618953015 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P02AtanDown ^ 2)) * q11EdgeS004G027082P02AtanH4) = N3.frac (-6348868615580442830046826004749251861618953015) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6348868615580442830046826004749251861618953015 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8998599300675898706574972120398756421089749938559 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G027082P02AtanDown ^ 2)) * q11EdgeS004G027082P02AtanH4)) = N3.frac (8998599300675898706574972120398756421089749938559) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8998599300675898706574972120398756421089749938559 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8998599300675898706574972120398756421089749938559 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G027082P02AtanDown ^ 2)) * q11EdgeS004G027082P02AtanH4)) = q11EdgeS004G027082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P02AtanDown ^ 2) 3 2 q11EdgeS004G027082P02AtanH4 q11EdgeS004G027082P02AtanH3 q11EdgeS004G027082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_528995e8d9d30d2d : q11EdgeS004G027082P02AtanH2 = N3.frac (19045269118686882598690853929849215429654161072249749955889351013639682917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G027082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P02AtanH2_exact : hsum (-q11EdgeS004G027082P02AtanDown ^ 2) 2 4 = q11EdgeS004G027082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G027082P02AtanDown = N3.frac (43814051279) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43814051279 : Int) * (43814051279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1919671089478841535841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanDown) = N3.frac (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P02AtanDown ^ 2) = (q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanDown) := pow_two q11EdgeS004G027082P02AtanDown
  have hBridge8 : (q11EdgeS004G027082P02AtanDown ^ 2) = N3.frac (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P02AtanDown ^ 2)) = N3.frac (-1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P02AtanH2 = N3.frac (19045269118686882598690853929849215429654161072249749955889351013639682917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_528995e8d9d30d2d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P02AtanH3 = N3.frac (8998599300675898706574972120398756421089749938559) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e716240237255810
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1919671089478841535841 : Int) * (8998599300675898706574972120398756421089749938559 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-17274350923312044015657864076539824908062599721312315004233226946393119 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P02AtanDown ^ 2)) * q11EdgeS004G027082P02AtanH3) = N3.frac (-17274350923312044015657864076539824908062599721312315004233226946393119) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-17274350923312044015657864076539824908062599721312315004233226946393119 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19045269118686882598690853929849215429654161072249749955889351013639682917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G027082P02AtanDown ^ 2)) * q11EdgeS004G027082P02AtanH3)) = N3.frac (19045269118686882598690853929849215429654161072249749955889351013639682917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19045269118686882598690853929849215429654161072249749955889351013639682917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19045269118686882598690853929849215429654161072249749955889351013639682917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G027082P02AtanDown ^ 2)) * q11EdgeS004G027082P02AtanH3)) = q11EdgeS004G027082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P02AtanDown ^ 2) 2 3 q11EdgeS004G027082P02AtanH3 q11EdgeS004G027082P02AtanH2 q11EdgeS004G027082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9b555a9b194efe18 : q11EdgeS004G027082P02AtanH1 = N3.frac (9600412107202806151722123121467567795813802199157472931048391850983792180623054294028550447242683) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G027082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P02AtanH1_exact : hsum (-q11EdgeS004G027082P02AtanDown ^ 2) 1 5 = q11EdgeS004G027082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G027082P02AtanDown = N3.frac (43814051279) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43814051279 : Int) * (43814051279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1919671089478841535841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanDown) = N3.frac (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P02AtanDown ^ 2) = (q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanDown) := pow_two q11EdgeS004G027082P02AtanDown
  have hBridge8 : (q11EdgeS004G027082P02AtanDown ^ 2) = N3.frac (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P02AtanDown ^ 2)) = N3.frac (-1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P02AtanH1 = N3.frac (9600412107202806151722123121467567795813802199157472931048391850983792180623054294028550447242683) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9b555a9b194efe18
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P02AtanH2 = N3.frac (19045269118686882598690853929849215429654161072249749955889351013639682917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_528995e8d9d30d2d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1919671089478841535841 : Int) * (19045269118686882598690853929849215429654161072249749955889351013639682917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-36560652518487384083541216914591158741368595068831558361112278057863222801320062520360530928197 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P02AtanDown ^ 2)) * q11EdgeS004G027082P02AtanH2) = N3.frac (-36560652518487384083541216914591158741368595068831558361112278057863222801320062520360530928197) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-36560652518487384083541216914591158741368595068831558361112278057863222801320062520360530928197 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9600412107202806151722123121467567795813802199157472931048391850983792180623054294028550447242683 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G027082P02AtanDown ^ 2)) * q11EdgeS004G027082P02AtanH2)) = N3.frac (9600412107202806151722123121467567795813802199157472931048391850983792180623054294028550447242683) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9600412107202806151722123121467567795813802199157472931048391850983792180623054294028550447242683 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9600412107202806151722123121467567795813802199157472931048391850983792180623054294028550447242683 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G027082P02AtanDown ^ 2)) * q11EdgeS004G027082P02AtanH2)) = q11EdgeS004G027082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P02AtanDown ^ 2) 1 4 q11EdgeS004G027082P02AtanH2 q11EdgeS004G027082P02AtanH1 q11EdgeS004G027082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2e0a3b87a7935eec : q11EdgeS004G027082P02AtanH0 = N3.frac (8719359260543159838407748102453712447963170942148311960004669509334738882142276813997535861250684133092125402359070014757) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G027082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P02AtanH0_exact : hsum (-q11EdgeS004G027082P02AtanDown ^ 2) 0 6 = q11EdgeS004G027082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G027082P02AtanDown = N3.frac (43814051279) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43814051279 : Int) * (43814051279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1919671089478841535841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanDown) = N3.frac (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P02AtanDown ^ 2) = (q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanDown) := pow_two q11EdgeS004G027082P02AtanDown
  have hBridge8 : (q11EdgeS004G027082P02AtanDown ^ 2) = N3.frac (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P02AtanDown ^ 2)) = N3.frac (-1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P02AtanH0 = N3.frac (8719359260543159838407748102453712447963170942148311960004669509334738882142276813997535861250684133092125402359070014757) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2e0a3b87a7935eec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P02AtanH1 = N3.frac (9600412107202806151722123121467567795813802199157472931048391850983792180623054294028550447242683) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9b555a9b194efe18
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1919671089478841535841 : Int) * (9600412107202806151722123121467567795813802199157472931048391850983792180623054294028550447242683 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-18429633569279871707251830154135349451312038470105493079544035990792377904944611189691823432594759413152420771369501403 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P02AtanDown ^ 2)) * q11EdgeS004G027082P02AtanH1) = N3.frac (-18429633569279871707251830154135349451312038470105493079544035990792377904944611189691823432594759413152420771369501403) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-18429633569279871707251830154135349451312038470105493079544035990792377904944611189691823432594759413152420771369501403 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8719359260543159838407748102453712447963170942148311960004669509334738882142276813997535861250684133092125402359070014757 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G027082P02AtanDown ^ 2)) * q11EdgeS004G027082P02AtanH1)) = N3.frac (8719359260543159838407748102453712447963170942148311960004669509334738882142276813997535861250684133092125402359070014757) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8719359260543159838407748102453712447963170942148311960004669509334738882142276813997535861250684133092125402359070014757 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8719359260543159838407748102453712447963170942148311960004669509334738882142276813997535861250684133092125402359070014757 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G027082P02AtanDown ^ 2)) * q11EdgeS004G027082P02AtanH1)) = q11EdgeS004G027082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P02AtanDown ^ 2) 0 5 q11EdgeS004G027082P02AtanH1 q11EdgeS004G027082P02AtanH0 q11EdgeS004G027082P02AtanH1_exact hBridge33
theorem q11EdgeS004G027082P02AtanP0_exact : (q11EdgeS004G027082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G027082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G027082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G027082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a7d3e2a30c4f71c5 : q11EdgeS004G027082P02AtanP1 = N3.frac (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G027082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P02AtanP1_exact : (q11EdgeS004G027082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G027082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G027082P02AtanP1 = N3.frac (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a7d3e2a30c4f71c5
  have hBridge2 : q11EdgeS004G027082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G027082P02AtanDown = N3.frac (43814051279) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43814051279 : Int) * (43814051279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1919671089478841535841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanDown) = N3.frac (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P02AtanDown ^ 2) = (q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanDown) := pow_two q11EdgeS004G027082P02AtanDown
  have hBridge10 : (q11EdgeS004G027082P02AtanDown ^ 2) = N3.frac (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1919671089478841535841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1919671089478841535841 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P02AtanP0 * (q11EdgeS004G027082P02AtanDown ^ 2)) = N3.frac (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1919671089478841535841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1919671089478841535841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P02AtanP0 * (q11EdgeS004G027082P02AtanDown ^ 2)) = q11EdgeS004G027082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P02AtanDown ^ 2) 0 q11EdgeS004G027082P02AtanP0 q11EdgeS004G027082P02AtanP1 q11EdgeS004G027082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_32d6de74f16d895d : q11EdgeS004G027082P02AtanP2 = N3.frac (3685137091780882426361939218144567687577281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G027082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P02AtanP2_exact : (q11EdgeS004G027082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G027082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G027082P02AtanP2 = N3.frac (3685137091780882426361939218144567687577281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_32d6de74f16d895d
  have hBridge2 : q11EdgeS004G027082P02AtanP1 = N3.frac (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a7d3e2a30c4f71c5
  have hBridge3 : q11EdgeS004G027082P02AtanDown = N3.frac (43814051279) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43814051279 : Int) * (43814051279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1919671089478841535841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanDown) = N3.frac (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P02AtanDown ^ 2) = (q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanDown) := pow_two q11EdgeS004G027082P02AtanDown
  have hBridge10 : (q11EdgeS004G027082P02AtanDown ^ 2) = N3.frac (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1919671089478841535841 : Int) * (1919671089478841535841 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3685137091780882426361939218144567687577281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P02AtanP1 * (q11EdgeS004G027082P02AtanDown ^ 2)) = N3.frac (3685137091780882426361939218144567687577281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3685137091780882426361939218144567687577281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3685137091780882426361939218144567687577281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P02AtanP1 * (q11EdgeS004G027082P02AtanDown ^ 2)) = q11EdgeS004G027082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P02AtanDown ^ 2) 1 q11EdgeS004G027082P02AtanP1 q11EdgeS004G027082P02AtanP2 q11EdgeS004G027082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_aef1609a9c556d58 : q11EdgeS004G027082P02AtanP3 = N3.frac (7074251135857896221608180085928788373609126314819496090418828321) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G027082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P02AtanP3_exact : (q11EdgeS004G027082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G027082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G027082P02AtanP3 = N3.frac (7074251135857896221608180085928788373609126314819496090418828321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_aef1609a9c556d58
  have hBridge2 : q11EdgeS004G027082P02AtanP2 = N3.frac (3685137091780882426361939218144567687577281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_32d6de74f16d895d
  have hBridge3 : q11EdgeS004G027082P02AtanDown = N3.frac (43814051279) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43814051279 : Int) * (43814051279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1919671089478841535841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanDown) = N3.frac (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P02AtanDown ^ 2) = (q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanDown) := pow_two q11EdgeS004G027082P02AtanDown
  have hBridge10 : (q11EdgeS004G027082P02AtanDown ^ 2) = N3.frac (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3685137091780882426361939218144567687577281 : Int) * (1919671089478841535841 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (7074251135857896221608180085928788373609126314819496090418828321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P02AtanP2 * (q11EdgeS004G027082P02AtanDown ^ 2)) = N3.frac (7074251135857896221608180085928788373609126314819496090418828321) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7074251135857896221608180085928788373609126314819496090418828321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (7074251135857896221608180085928788373609126314819496090418828321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P02AtanP2 * (q11EdgeS004G027082P02AtanDown ^ 2)) = q11EdgeS004G027082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P02AtanDown ^ 2) 2 q11EdgeS004G027082P02AtanP2 q11EdgeS004G027082P02AtanP3 q11EdgeS004G027082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_10aa57178a4ee503 : q11EdgeS004G027082P02AtanP4 = N3.frac (13580235385219259867802694170745082596891822750883357455127890615703958327171347352961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G027082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P02AtanP4_exact : (q11EdgeS004G027082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G027082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G027082P02AtanP4 = N3.frac (13580235385219259867802694170745082596891822750883357455127890615703958327171347352961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_10aa57178a4ee503
  have hBridge2 : q11EdgeS004G027082P02AtanP3 = N3.frac (7074251135857896221608180085928788373609126314819496090418828321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_aef1609a9c556d58
  have hBridge3 : q11EdgeS004G027082P02AtanDown = N3.frac (43814051279) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43814051279 : Int) * (43814051279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1919671089478841535841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanDown) = N3.frac (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P02AtanDown ^ 2) = (q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanDown) := pow_two q11EdgeS004G027082P02AtanDown
  have hBridge10 : (q11EdgeS004G027082P02AtanDown ^ 2) = N3.frac (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7074251135857896221608180085928788373609126314819496090418828321 : Int) * (1919671089478841535841 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (13580235385219259867802694170745082596891822750883357455127890615703958327171347352961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P02AtanP3 * (q11EdgeS004G027082P02AtanDown ^ 2)) = N3.frac (13580235385219259867802694170745082596891822750883357455127890615703958327171347352961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13580235385219259867802694170745082596891822750883357455127890615703958327171347352961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (13580235385219259867802694170745082596891822750883357455127890615703958327171347352961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P02AtanP3 * (q11EdgeS004G027082P02AtanDown ^ 2)) = q11EdgeS004G027082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P02AtanDown ^ 2) 3 q11EdgeS004G027082P02AtanP3 q11EdgeS004G027082P02AtanP4 q11EdgeS004G027082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7f7ea043b15de990 : q11EdgeS004G027082P02AtanP5 = N3.frac (26069585257322971863139478621520101352847466637377311616828558835781334567029973181421699372190135158975201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G027082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P02AtanP5_exact : (q11EdgeS004G027082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G027082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G027082P02AtanP5 = N3.frac (26069585257322971863139478621520101352847466637377311616828558835781334567029973181421699372190135158975201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7f7ea043b15de990
  have hBridge2 : q11EdgeS004G027082P02AtanP4 = N3.frac (13580235385219259867802694170745082596891822750883357455127890615703958327171347352961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_10aa57178a4ee503
  have hBridge3 : q11EdgeS004G027082P02AtanDown = N3.frac (43814051279) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43814051279 : Int) * (43814051279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1919671089478841535841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanDown) = N3.frac (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P02AtanDown ^ 2) = (q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanDown) := pow_two q11EdgeS004G027082P02AtanDown
  have hBridge10 : (q11EdgeS004G027082P02AtanDown ^ 2) = N3.frac (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13580235385219259867802694170745082596891822750883357455127890615703958327171347352961 : Int) * (1919671089478841535841 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (26069585257322971863139478621520101352847466637377311616828558835781334567029973181421699372190135158975201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P02AtanP4 * (q11EdgeS004G027082P02AtanDown ^ 2)) = N3.frac (26069585257322971863139478621520101352847466637377311616828558835781334567029973181421699372190135158975201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26069585257322971863139478621520101352847466637377311616828558835781334567029973181421699372190135158975201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (26069585257322971863139478621520101352847466637377311616828558835781334567029973181421699372190135158975201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P02AtanP4 * (q11EdgeS004G027082P02AtanDown ^ 2)) = q11EdgeS004G027082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P02AtanDown ^ 2) 4 q11EdgeS004G027082P02AtanP4 q11EdgeS004G027082P02AtanP5 q11EdgeS004G027082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2b8e38d79ee6c9ee : q11EdgeS004G027082P02AtanP6 = N3.frac (50045029133186734864583744923381848998539740416516734678617389977394764708679937262137883322115860530950822031056946942471679041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G027082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P02AtanP6_exact : (q11EdgeS004G027082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G027082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G027082P02AtanP6 = N3.frac (50045029133186734864583744923381848998539740416516734678617389977394764708679937262137883322115860530950822031056946942471679041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2b8e38d79ee6c9ee
  have hBridge2 : q11EdgeS004G027082P02AtanP5 = N3.frac (26069585257322971863139478621520101352847466637377311616828558835781334567029973181421699372190135158975201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7f7ea043b15de990
  have hBridge3 : q11EdgeS004G027082P02AtanDown = N3.frac (43814051279) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43814051279 : Int) * (43814051279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1919671089478841535841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanDown) = N3.frac (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P02AtanDown ^ 2) = (q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanDown) := pow_two q11EdgeS004G027082P02AtanDown
  have hBridge10 : (q11EdgeS004G027082P02AtanDown ^ 2) = N3.frac (1919671089478841535841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26069585257322971863139478621520101352847466637377311616828558835781334567029973181421699372190135158975201 : Int) * (1919671089478841535841 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (50045029133186734864583744923381848998539740416516734678617389977394764708679937262137883322115860530950822031056946942471679041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P02AtanP5 * (q11EdgeS004G027082P02AtanDown ^ 2)) = N3.frac (50045029133186734864583744923381848998539740416516734678617389977394764708679937262137883322115860530950822031056946942471679041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50045029133186734864583744923381848998539740416516734678617389977394764708679937262137883322115860530950822031056946942471679041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (50045029133186734864583744923381848998539740416516734678617389977394764708679937262137883322115860530950822031056946942471679041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P02AtanP5 * (q11EdgeS004G027082P02AtanDown ^ 2)) = q11EdgeS004G027082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P02AtanDown ^ 2) 5 q11EdgeS004G027082P02AtanP5 q11EdgeS004G027082P02AtanP6 q11EdgeS004G027082P02AtanP5_exact hBridge19
def q11EdgeS004G027082P02AtanSeries : QI := ⟨((1501001058151794002060874388198798053522838957686543562267553186479043798688636365194860889114835850956008681599327891430583679556396105886338370258214511481 : Rat) / (45045 * 2 ^ 507)), ((1501001058168974622527606241437974816107809848475055243426102004738356254604078266203309031295537341818017677509405481900059063824207282156004008225626725511 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G027082P02AtanShifted : QI := ⟨((977677673889827983734508012269520469948085060065292546959324589992922185327915148001212324353697201194842189710353874097683660643365949051002503595615524703820682606850089 : Rat) / (4295825958251953125 * 2 ^ 507)), ((195535534778293291076842502071491374673771868492987334374440018788659848235704281336825451827882455284584068268868385972616903345174168223299555865464699983829229742867243 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS004G027082P02AtanPositive : QI := ⟨((369927672703652434752575677319753704841106862315897591355242166921120844005133161353814341817134325757571127678344824340132833360385697387225438567606953925923820055280853 : Rat) / (859165191650390625 * 2 ^ 507)), ((1849638363519900645421582511147439895310313973000958204968602857169507267907660911867751435549795429926866218084111857199882264747624659726635297629869051456888364206477271 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G027082P02AtanValue : QI := ⟨((1129879610415 : Rat) / 1099511627776), ((1129879610417 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e07c4af207fcc985 : q11EdgeS004G027082P02AtanSeries.lo = N3.frac (1501001058151794002060874388198798053522838957686543562267553186479043798688636365194860889114835850956008681599327891430583679556396105886338370258214511481) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G027082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1ed9a3f5234dbbb6 : q11EdgeS004G027082P02AtanSeries.hi = N3.frac (1501001058168974622527606241437974816107809848475055243426102004738356254604078266203309031295537341818017677509405481900059063824207282156004008225626725511) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G027082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P02AtanSeries_exact : atser q11EdgeS004G027082P02AtanRatio = q11EdgeS004G027082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G027082P02AtanRatio q11EdgeS004G027082P02AtanDown q11EdgeS004G027082P02AtanUp q11EdgeS004G027082P02AtanH0 q11EdgeS004G027082P02AtanP6 q11EdgeS004G027082P02AtanSeries
    q11EdgeS004G027082P02AtanDown_exact q11EdgeS004G027082P02AtanUp_exact q11EdgeS004G027082P02AtanH0_exact q11EdgeS004G027082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P02AtanDown = N3.frac (43814051279) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G027082P02AtanUp = N3.frac (87628102559) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G027082P02AtanH0 = N3.frac (8719359260543159838407748102453712447963170942148311960004669509334738882142276813997535861250684133092125402359070014757) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2e0a3b87a7935eec
  have hBridge7 : q11EdgeS004G027082P02AtanP6 = N3.frac (50045029133186734864583744923381848998539740416516734678617389977394764708679937262137883322115860530950822031056946942471679041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2b8e38d79ee6c9ee
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (43814051279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43814051279 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G027082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (43814051279 : Int) * (8719359260543159838407748102453712447963170942148311960004669509334738882142276813997535861250684133092125402359070014757 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (382030453761461526552690429071821902918978990762728882638933586961440018558256853702300781204478903681130043210058801197314484724203 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanH0) = N3.frac (382030453761461526552690429071821902918978990762728882638933586961440018558256853702300781204478903681130043210058801197314484724203) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (43814051279 : Int) * (50045029133186734864583744923381848998539740416516734678617389977394764708679937262137883322115860530950822031056946942471679041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2192675472700492522039449321062908258119854982728613031770579909290714871772242267601812085043703188082291483095932003906636408507603543439 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanP6) = N3.frac (2192675472700492522039449321062908258119854982728613031770579909290714871772242267601812085043703188082291483095932003906636408507603543439) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2192675472700492522039449321062908258119854982728613031770579909290714871772242267601812085043703188082291483095932003906636408507603543439 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2192675472700492522039449321062908258119854982728613031770579909290714871772242267601812085043703188082291483095932003906636408507603543439 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanP6) / (13 : Rat)) = N3.frac (2192675472700492522039449321062908258119854982728613031770579909290714871772242267601812085043703188082291483095932003906636408507603543439) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((382030453761461526552690429071821902918978990762728882638933586961440018558256853702300781204478903681130043210058801197314484724203 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2192675472700492522039449321062908258119854982728613031770579909290714871772242267601812085043703188082291483095932003906636408507603543439 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1501001058151794002060874388198798053522838957686543562267553186479043798688636365194860889114835850956008681599327891430583679556396105886338370258214511481 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanH0) - ((q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanP6) / (13 : Rat))) = N3.frac (1501001058151794002060874388198798053522838957686543562267553186479043798688636365194860889114835850956008681599327891430583679556396105886338370258214511481) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((382030453761461526552690429071821902918978990762728882638933586961440018558256853702300781204478903681130043210058801197314484724203 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2192675472700492522039449321062908258119854982728613031770579909290714871772242267601812085043703188082291483095932003906636408507603543439 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1501001058151809197301900202611975786906633923640772332862583495767353968807407749848922270753750331513758034462421301710561534365183178876649327950770543751 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanH0) + ((q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanP6) / (13 : Rat))) = N3.frac (1501001058151809197301900202611975786906633923640772332862583495767353968807407749848922270753750331513758034462421301710561534365183178876649327950770543751) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((87628102559 : Int) * 549755813888 - (43814051279 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G027082P02AtanUp - q11EdgeS004G027082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1501001058151809197301900202611975786906633923640772332862583495767353968807407749848922270753750331513758034462421301710561534365183178876649327950770543751 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1501001058168974622527606241437974816107809848475055243426102004738356254604078266203309031295537341818017677509405481900059063824207282156004008225626725511 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanH0) + ((q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G027082P02AtanUp - q11EdgeS004G027082P02AtanDown)) = N3.frac (1501001058168974622527606241437974816107809848475055243426102004738356254604078266203309031295537341818017677509405481900059063824207282156004008225626725511) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G027082P02AtanSeries.lo = N3.frac (1501001058151794002060874388198798053522838957686543562267553186479043798688636365194860889114835850956008681599327891430583679556396105886338370258214511481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e07c4af207fcc985
  have hBridge52 : q11EdgeS004G027082P02AtanSeries.hi = N3.frac (1501001058168974622527606241437974816107809848475055243426102004738356254604078266203309031295537341818017677509405481900059063824207282156004008225626725511) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1ed9a3f5234dbbb6
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1501001058151794002060874388198798053522838957686543562267553186479043798688636365194860889114835850956008681599327891430583679556396105886338370258214511481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1501001058151794002060874388198798053522838957686543562267553186479043798688636365194860889114835850956008681599327891430583679556396105886338370258214511481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanH0) - ((q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanP6) / (13 : Rat))) = q11EdgeS004G027082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1501001058168974622527606241437974816107809848475055243426102004738356254604078266203309031295537341818017677509405481900059063824207282156004008225626725511 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1501001058168974622527606241437974816107809848475055243426102004738356254604078266203309031295537341818017677509405481900059063824207282156004008225626725511 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanH0) + ((q11EdgeS004G027082P02AtanDown * q11EdgeS004G027082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G027082P02AtanUp - q11EdgeS004G027082P02AtanDown)) = q11EdgeS004G027082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ac3085caf1920a38 : q11EdgeS004G027082P02AtanShifted.lo = N3.frac (977677673889827983734508012269520469948085060065292546959324589992922185327915148001212324353697201194842189710353874097683660643365949051002503595615524703820682606850089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G027082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_13c9280b59277d7f : q11EdgeS004G027082P02AtanShifted.hi = N3.frac (195535534778293291076842502071491374673771868492987334374440018788659848235704281336825451827882455284584068268868385972616903345174168223299555865464699983829229742867243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G027082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P02AtanShifted_exact : atanS q11EdgeS004G027082P02AtanReduced = q11EdgeS004G027082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G027082P02AtanReduced q11EdgeS004G027082P02AtanRatio q11EdgeS004G027082P02AtanIndex q11EdgeS004G027082P02AtanSeries q11EdgeS004G027082P02AtanShifted
    q11EdgeS004G027082P02AtanIndex_exact q11EdgeS004G027082P02AtanRatio_exact q11EdgeS004G027082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G027082P02AtanSeries.lo = N3.frac (1501001058151794002060874388198798053522838957686543562267553186479043798688636365194860889114835850956008681599327891430583679556396105886338370258214511481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e07c4af207fcc985
  have hBridge9 : q11EdgeS004G027082P02AtanSeries.hi = N3.frac (1501001058168974622527606241437974816107809848475055243426102004738356254604078266203309031295537341818017677509405481900059063824207282156004008225626725511) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1ed9a3f5234dbbb6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1501001058151794002060874388198798053522838957686543562267553186479043798688636365194860889114835850956008681599327891430583679556396105886338370258214511481 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (977677673889827983734508012269520469948085060065292546959324589992922185327915148001212324353697201194842189710353874097683660643365949051002503595615524703820682606850089 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G027082P02AtanSeries.lo) = N3.frac (977677673889827983734508012269520469948085060065292546959324589992922185327915148001212324353697201194842189710353874097683660643365949051002503595615524703820682606850089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1501001058168974622527606241437974816107809848475055243426102004738356254604078266203309031295537341818017677509405481900059063824207282156004008225626725511 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (195535534778293291076842502071491374673771868492987334374440018788659848235704281336825451827882455284584068268868385972616903345174168223299555865464699983829229742867243 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G027082P02AtanSeries.hi) = N3.frac (195535534778293291076842502071491374673771868492987334374440018788659848235704281336825451827882455284584068268868385972616903345174168223299555865464699983829229742867243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G027082P02AtanShifted.lo = N3.frac (977677673889827983734508012269520469948085060065292546959324589992922185327915148001212324353697201194842189710353874097683660643365949051002503595615524703820682606850089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ac3085caf1920a38
  have hBridge21 : q11EdgeS004G027082P02AtanShifted.hi = N3.frac (195535534778293291076842502071491374673771868492987334374440018788659848235704281336825451827882455284584068268868385972616903345174168223299555865464699983829229742867243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_13c9280b59277d7f
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (977677673889827983734508012269520469948085060065292546959324589992922185327915148001212324353697201194842189710353874097683660643365949051002503595615524703820682606850089 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (977677673889827983734508012269520469948085060065292546959324589992922185327915148001212324353697201194842189710353874097683660643365949051002503595615524703820682606850089 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G027082P02AtanSeries.lo) = q11EdgeS004G027082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (195535534778293291076842502071491374673771868492987334374440018788659848235704281336825451827882455284584068268868385972616903345174168223299555865464699983829229742867243 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (195535534778293291076842502071491374673771868492987334374440018788659848235704281336825451827882455284584068268868385972616903345174168223299555865464699983829229742867243 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G027082P02AtanSeries.hi) = q11EdgeS004G027082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G027082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a74dcc9497e9d0c5 : q11EdgeS004G027082P02AtanPositive.lo = N3.frac (369927672703652434752575677319753704841106862315897591355242166921120844005133161353814341817134325757571127678344824340132833360385697387225438567606953925923820055280853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G027082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d951f630345bc495 : q11EdgeS004G027082P02AtanPositive.hi = N3.frac (1849638363519900645421582511147439895310313973000958204968602857169507267907660911867751435549795429926866218084111857199882264747624659726635297629869051456888364206477271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G027082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P02AtanPositive_exact : atanP q11EdgeS004G027082P02AtanMagnitude = q11EdgeS004G027082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G027082P02AtanMagnitude q11EdgeS004G027082P02AtanReduced q11EdgeS004G027082P02AtanShifted q11EdgeS004G027082P02AtanPositive
    q11EdgeS004G027082P02AtanReduced_exact q11EdgeS004G027082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P02AtanMagnitude = N3.frac (8827606864126517790101) (5329722035150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt7 : (1 : Int) * 5329722035150000000000 < (8827606864126517790101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3497884828976517790100 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G027082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G027082P02AtanShifted.lo = N3.frac (977677673889827983734508012269520469948085060065292546959324589992922185327915148001212324353697201194842189710353874097683660643365949051002503595615524703820682606850089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ac3085caf1920a38
  have hBridge24 : q11EdgeS004G027082P02AtanShifted.hi = N3.frac (195535534778293291076842502071491374673771868492987334374440018788659848235704281336825451827882455284584068268868385972616903345174168223299555865464699983829229742867243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_13c9280b59277d7f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (195535534778293291076842502071491374673771868492987334374440018788659848235704281336825451827882455284584068268868385972616903345174168223299555865464699983829229742867243 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (369927672703652434752575677319753704841106862315897591355242166921120844005133161353814341817134325757571127678344824340132833360385697387225438567606953925923820055280853 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G027082P02AtanShifted.hi) = N3.frac (369927672703652434752575677319753704841106862315897591355242166921120844005133161353814341817134325757571127678344824340132833360385697387225438567606953925923820055280853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (977677673889827983734508012269520469948085060065292546959324589992922185327915148001212324353697201194842189710353874097683660643365949051002503595615524703820682606850089 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1849638363519900645421582511147439895310313973000958204968602857169507267907660911867751435549795429926866218084111857199882264747624659726635297629869051456888364206477271 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G027082P02AtanShifted.lo) = N3.frac (1849638363519900645421582511147439895310313973000958204968602857169507267907660911867751435549795429926866218084111857199882264747624659726635297629869051456888364206477271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G027082P02AtanPositive.lo = N3.frac (369927672703652434752575677319753704841106862315897591355242166921120844005133161353814341817134325757571127678344824340132833360385697387225438567606953925923820055280853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a74dcc9497e9d0c5
  have hBridge46 : q11EdgeS004G027082P02AtanPositive.hi = N3.frac (1849638363519900645421582511147439895310313973000958204968602857169507267907660911867751435549795429926866218084111857199882264747624659726635297629869051456888364206477271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d951f630345bc495
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (369927672703652434752575677319753704841106862315897591355242166921120844005133161353814341817134325757571127678344824340132833360385697387225438567606953925923820055280853 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (369927672703652434752575677319753704841106862315897591355242166921120844005133161353814341817134325757571127678344824340132833360385697387225438567606953925923820055280853 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G027082P02AtanShifted.hi) = q11EdgeS004G027082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1849638363519900645421582511147439895310313973000958204968602857169507267907660911867751435549795429926866218084111857199882264747624659726635297629869051456888364206477271 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1849638363519900645421582511147439895310313973000958204968602857169507267907660911867751435549795429926866218084111857199882264747624659726635297629869051456888364206477271 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G027082P02AtanShifted.lo) = q11EdgeS004G027082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G027082P02AtanValue_exact : atanI q11EdgeS004G027082P02AtanArgument = q11EdgeS004G027082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G027082P02AtanArgument q11EdgeS004G027082P02AtanMagnitude q11EdgeS004G027082P02AtanPositive q11EdgeS004G027082P02AtanValue
    q11EdgeS004G027082P02AtanMagnitude_exact q11EdgeS004G027082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P02AtanArgument = N3.frac (8827606864126517790101) (5329722035150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt7 : (0 : Int) * 5329722035150000000000 ≤ (8827606864126517790101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8827606864126517790101 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G027082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082P02AtanPositive.lo = N3.frac (369927672703652434752575677319753704841106862315897591355242166921120844005133161353814341817134325757571127678344824340132833360385697387225438567606953925923820055280853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a74dcc9497e9d0c5
  have hBridge10 : q11EdgeS004G027082P02AtanPositive.hi = N3.frac (1849638363519900645421582511147439895310313973000958204968602857169507267907660911867751435549795429926866218084111857199882264747624659726635297629869051456888364206477271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d951f630345bc495
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1129879610415 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (369927672703652434752575677319753704841106862315897591355242166921120844005133161353814341817134325757571127678344824340132833360385697387225438567606953925923820055280853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 350228140485615740655562732056609598202720757439011237291403951523525564535350677265628001103429462021125787548474918840557153581317361345441260455325113553964986875772928 rfl
  have hInt13 : (369927672703652434752575677319753704841106862315897591355242166921120844005133161353814341817134325757571127678344824340132833360385697387225438567606953925923820055280853 : Int) * 1099511627776 < ((1129879610415 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9756917943782966704652428816435332977939987102028443964149905107066102600998359171669121232557727331563886979176310159956008823734903132310652448150086446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS004G027082P02AtanPositive.lo) = N3.frac (1129879610415) 1099511627776 := root129_rdn_cert (1129879610415 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1129879610417 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1849638363519900645421582511147439895310313973000958204968602857169507267907660911867751435549795429926866218084111857199882264747624659726635297629869051456888364206477271 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1752734050807699867751438437423880318449202649661532128533211631044776656508551357200839849775256695004788979987949296711220554306252026128943582500013616577758799956279295 rfl
  have hInt17 : (1849638363519900645421582511147439895310313973000958204968602857169507267907660911867751435549795429926866218084111857199882264747624659726635297629869051456888364206477271 : Int) * 1099511627776 ≤ (1129879610417 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 47191241339293669049637366941344337454101073043666277744557652108181679173193824985645761904679251758659392650306848291345257719009296259815982017362383422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS004G027082P02AtanPositive.hi) = N3.frac (1129879610417) 1099511627776 := root129_rup_cert (1129879610417 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G027082P02AtanValue.lo = N3.frac (1129879610415) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G027082P02AtanValue.hi = N3.frac (1129879610417) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1129879610415 : Int) * 1099511627776 = (1129879610415 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G027082P02AtanPositive.lo) = q11EdgeS004G027082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1129879610417 : Int) * 1099511627776 = (1129879610417 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G027082P02AtanPositive.hi) = q11EdgeS004G027082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G027082P02 : EV := ⟨⟨((236394610191 : Rat) / 1099511627776), ((118197305199 : Rat) / 549755813888)⟩, ⟨((1160491850309 : Rat) / 2199023255552), ((580245925295 : Rat) / 1099511627776)⟩, ⟨((1129879610415 : Rat) / 1099511627776), ((1129879610417 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G027082P02AtU_exact : edge q11EdgeS004G027082P02U q11EdgeS004G027082Y = q11EdgeS004G027082P02 := by
  refine q11Edge082_exact q11EdgeS004G027082P02U q11EdgeS004G027082Y q11EdgeS004G027082P02LogArgument q11EdgeS004G027082P02AtanArgument q11EdgeS004G027082P02LogValue q11EdgeS004G027082P02AtanValue q11EdgeS004G027082P02
    q11EdgeS004G027082P02LogArgument_exact q11EdgeS004G027082P02AtanArgument_exact q11EdgeS004G027082P02LogValue_exact q11EdgeS004G027082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P02U = N3.frac (8827606864126517790101) (6083348409525503245000) := rfl
  have hBridge5 : q11EdgeS004G027082Y = N3.frac (1065944407030000000) (1216669681905100649) := rfl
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
  have hInt17 : 0 < (6083348409525503245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6083348409525503244999 rfl
  have hInt18 : (0 : Int) * 6083348409525503245000 ≤ (8827606864126517790101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8827606864126517790101 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G027082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1216669681905100649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1216669681905100648 rfl
  have hInt22 : (0 : Int) * 1216669681905100649 ≤ (1065944407030000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1065944407030000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G027082P02LogValue.lo = N3.frac (1160491850309) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G027082P02LogValue.hi = N3.frac (580245925295) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1160491850309 : Int) * (2199023255552 : Int) = (1160491850309 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P02LogValue.lo) = N3.frac (1160491850309) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (580245925295 : Int) * (1099511627776 : Int) = (580245925295 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P02LogValue.hi) = N3.frac (580245925295) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G027082P02AtanValue.lo = N3.frac (1129879610415) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G027082P02AtanValue.hi = N3.frac (1129879610417) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1160491850309 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1038531405243 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P02LogValue.lo) - (1 : Rat)) = N3.frac (-1038531405243) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13377424624171853473391040266240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8827606864126517790101 : Int) * (-1038531405243 : Int) * (13377424624171853473391040266240000 : Int) = (-9167746961534065086293830444899543 : Int) * 6083348409525503245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P02LogValue.lo) - (1 : Rat))) = N3.frac (-9167746961534065086293830444899543) (13377424624171853473391040266240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (614771352213780030946279424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1065944407030000000 : Int) * (1129879610415 : Int) * (614771352213780030946279424 : Int) = (553487523593338505155078125 : Int) * 1216669681905100649 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G027082Y * q11EdgeS004G027082P02AtanValue.lo) = N3.frac (553487523593338505155078125) (614771352213780030946279424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13377424624171853473391040266240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (614771352213780030946279424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13377424624171853473391040266240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9167746961534065086293830444899543 : Int) * 614771352213780030946279424 + (553487523593338505155078125 : Int) * 13377424624171853473391040266240000) * (13377424624171853473391040266240000 : Int) = (2876141551856980785880669555100457 : Int) * 13377424624171853473391040266240000 * 614771352213780030946279424 := rfl
  have hBridge57 : ((q11EdgeS004G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P02AtanValue.lo)) = N3.frac (2876141551856980785880669555100457) (13377424624171853473391040266240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((580245925295 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-519265702481 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P02LogValue.hi) - (1 : Rat)) = N3.frac (-519265702481) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6688712312085926736695520133120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8827606864126517790101 : Int) * (-519265702481 : Int) * (6688712312085926736695520133120000 : Int) = (-4583873479526753778737139472940581 : Int) * 6083348409525503245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P02LogValue.hi) - (1 : Rat))) = N3.frac (-4583873479526753778737139472940581) (6688712312085926736695520133120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10451112987634260526086750208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1065944407030000000 : Int) * (1129879610417 : Int) * (10451112987634260526086750208 : Int) = (9409287901103409968996171875 : Int) * 1216669681905100649 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G027082Y * q11EdgeS004G027082P02AtanValue.hi) = N3.frac (9409287901103409968996171875) (10451112987634260526086750208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6688712312085926736695520133120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10451112987634260526086750208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6688712312085926736695520133120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4583873479526753778737139472940581 : Int) * 10451112987634260526086750208 + (9409287901103409968996171875 : Int) * 6688712312085926736695520133120000) * (6688712312085926736695520133120000 : Int) = (1438070777179428601420410527059419 : Int) * 6688712312085926736695520133120000 * 10451112987634260526086750208 := rfl
  have hBridge77 : ((q11EdgeS004G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P02AtanValue.hi)) = N3.frac (1438070777179428601420410527059419) (6688712312085926736695520133120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13377424624171853473391040266240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (236394610191 : Int) * 13377424624171853473391040266240000 ≤ (2876141551856980785880669555100457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5869681396166345571479542019653632 rfl
  have hInt80 : (2876141551856980785880669555100457 : Int) * 1099511627776 < ((236394610191 : Int)+1) * 13377424624171853473391040266240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7507743228005507901911498246586367 rfl
  have hBridge81 : (rdn ((q11EdgeS004G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P02AtanValue.lo))) = N3.frac (236394610191) 1099511627776 := root129_rdn_cert (236394610191 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6688712312085926736695520133120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((236394610398 : Int)-1) * 6688712312085926736695520133120000 < (1438070777179428601420410527059419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481210261503599233095903314182143 rfl
  have hInt84 : (1438070777179428601420410527059419 : Int) * 1099511627776 ≤ (236394610398 : Int) * 6688712312085926736695520133120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6207502050582327503599616818937856 rfl
  have hBridge85 : (rup ((q11EdgeS004G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P02AtanValue.hi))) = N3.frac (236394610398) 1099511627776 := root129_rup_cert (236394610398 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G027082P02.g.lo = N3.frac (236394610191) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (236394610191 : Int) * 1099511627776 = (236394610191 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P02AtanValue.lo))) = q11EdgeS004G027082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G027082P02.g.hi = N3.frac (118197305199) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (236394610398 : Int) * 549755813888 = (118197305199 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P02AtanValue.hi))) = q11EdgeS004G027082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G027082P02.l.lo = N3.frac (1160491850309) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1160491850309 : Int) * 2199023255552 = (1160491850309 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P02LogValue.lo) = q11EdgeS004G027082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G027082P02.l.hi = N3.frac (580245925295) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (580245925295 : Int) * 1099511627776 = (580245925295 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P02LogValue.hi) = q11EdgeS004G027082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G027082P02.a.lo = N3.frac (1129879610415) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1129879610415 : Int) * 1099511627776 = (1129879610415 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G027082P02AtanValue.lo = q11EdgeS004G027082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G027082P02.a.hi = N3.frac (1129879610417) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1129879610417 : Int) * 1099511627776 = (1129879610417 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G027082P02AtanValue.hi = q11EdgeS004G027082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G027082P02_exact : edge (q11EdgeS004G027082X - pinnedEdge 2) q11EdgeS004G027082Y = q11EdgeS004G027082P02 := by
  rw [q11EdgeS004G027082P02U_exact]
  exact q11EdgeS004G027082P02AtU_exact

end Li2Lean.P0.Q11Data
end
