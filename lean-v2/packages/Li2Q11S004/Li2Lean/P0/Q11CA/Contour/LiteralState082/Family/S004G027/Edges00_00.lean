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
def q11EdgeS004G027082P00U : Rat := ((10348443966507893601351 : Rat) / 6083348409525503245000)
def q11EdgeS004G027082P00LogArgument : Rat := ((135496229499917083940321986706425288509025201 : Rat) / 37007127871676469940066328070505530025000000)
def q11EdgeS004G027082P00AtanArgument : Rat := ((10348443966507893601351 : Rat) / 5329722035150000000000)
theorem q11EdgeS004G027082P00U_exact : q11EdgeS004G027082X - pinnedEdge 0 = q11EdgeS004G027082P00U := by
  have hBridge1 : q11EdgeS004G027082X = N3.frac (11869281068889269412601) (6083348409525503245000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11869281068889269412601 : Int) * 32 - (8 : Int) * 6083348409525503245000) * (6083348409525503245000 : Int) = (10348443966507893601351 : Int) * 6083348409525503245000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G027082X - pinnedEdge 0) = N3.frac (10348443966507893601351) (6083348409525503245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G027082P00U = N3.frac (10348443966507893601351) (6083348409525503245000) := rfl
  have hInt9 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10348443966507893601351 : Int) * 6083348409525503245000 = (10348443966507893601351 : Int) * 6083348409525503245000 := rfl
  have hBridge12 : (q11EdgeS004G027082X - pinnedEdge 0) = q11EdgeS004G027082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G027082P00LogArgument_exact : q11EdgeS004G027082P00U ^ 2 + q11EdgeS004G027082Y ^ 2 = q11EdgeS004G027082P00LogArgument := by
  have hBridge1 : q11EdgeS004G027082P00U = N3.frac (10348443966507893601351) (6083348409525503245000) := rfl
  have hInt2 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10348443966507893601351 : Int) * (10348443966507893601351 : Int) * (37007127871676469940066328070505530025000000 : Int) = (107090292527953626104799486706425288509025201 : Int) * 6083348409525503245000 * 6083348409525503245000 := rfl
  have hBridge6 : (q11EdgeS004G027082P00U * q11EdgeS004G027082P00U) = N3.frac (107090292527953626104799486706425288509025201) (37007127871676469940066328070505530025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P00U ^ 2) = (q11EdgeS004G027082P00U * q11EdgeS004G027082P00U) := pow_two q11EdgeS004G027082P00U
  have hBridge8 : (q11EdgeS004G027082P00U ^ 2) = N3.frac (107090292527953626104799486706425288509025201) (37007127871676469940066328070505530025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((107090292527953626104799486706425288509025201 : Int) * 1480285114867058797602653122820221201 + (1136237478878538313420900000000000000 : Int) * 37007127871676469940066328070505530025000000) * (37007127871676469940066328070505530025000000 : Int) = (135496229499917083940321986706425288509025201 : Int) * 37007127871676469940066328070505530025000000 * 1480285114867058797602653122820221201 := rfl
  have hBridge21 : ((q11EdgeS004G027082P00U ^ 2) + (q11EdgeS004G027082Y ^ 2)) = N3.frac (135496229499917083940321986706425288509025201) (37007127871676469940066328070505530025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G027082P00LogArgument = N3.frac (135496229499917083940321986706425288509025201) (37007127871676469940066328070505530025000000) := rfl
  have hInt23 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (135496229499917083940321986706425288509025201 : Int) * 37007127871676469940066328070505530025000000 = (135496229499917083940321986706425288509025201 : Int) * 37007127871676469940066328070505530025000000 := rfl
  have hBridge26 : ((q11EdgeS004G027082P00U ^ 2) + (q11EdgeS004G027082Y ^ 2)) = q11EdgeS004G027082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G027082P00AtanArgument_exact : q11EdgeS004G027082P00U / q11EdgeS004G027082Y = q11EdgeS004G027082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G027082P00U = N3.frac (10348443966507893601351) (6083348409525503245000) := rfl
  have hBridge2 : q11EdgeS004G027082Y = N3.frac (1065944407030000000) (1216669681905100649) := rfl
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1065944407030000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10348443966507893601351 : Int) * 1216669681905100649 * (5329722035150000000000 : Int) = (10348443966507893601351 : Int) * 6083348409525503245000 * (1065944407030000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G027082P00U / q11EdgeS004G027082Y) = N3.frac (10348443966507893601351) (5329722035150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G027082P00AtanArgument = N3.frac (10348443966507893601351) (5329722035150000000000) := rfl
  have hInt10 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10348443966507893601351 : Int) * 5329722035150000000000 = (10348443966507893601351 : Int) * 5329722035150000000000 := rfl
  have hBridge13 : (q11EdgeS004G027082P00U / q11EdgeS004G027082Y) = q11EdgeS004G027082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G027082P00LogK : Int := 2
def q11EdgeS004G027082P00LogDown : Rat := ((503212787721 : Rat) / 549755813888)
def q11EdgeS004G027082P00LogUp : Rat := ((1006425575443 : Rat) / 1099511627776)
def q11EdgeS004G027082P00LogY : Rat := ((-46543026167 : Rat) / 1052968601609)
theorem q11EdgeS004G027082P00LogK_exact : logRed q11EdgeS004G027082P00LogArgument = q11EdgeS004G027082P00LogK := by
  have hBridge1 : q11EdgeS004G027082P00LogArgument = N3.frac (135496229499917083940321986706425288509025201) (37007127871676469940066328070505530025000000) := rfl
  have hInt2 : (37007127871676469940066328070505530025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (14575536316873823285013881161711890268014801 : Int) * 135496229499917083940321986706425288509025201 + (-53366211523457113044403860672354788210949038 : Int) * 37007127871676469940066328070505530025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G027082P00LogArgument.num = (135496229499917083940321986706425288509025201 : Int) ∧ q11EdgeS004G027082P00LogArgument.den = (37007127871676469940066328070505530025000000 : Nat) := N3.canonical hInt2 (14575536316873823285013881161711890268014801) (-53366211523457113044403860672354788210949038) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 135496229499917083940321986706425288509025201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (135496229499917083940321986706425288509025201 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 135496229499917083940321986706425288509025201 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (135496229499917083940321986706425288509025201 : Int) * 1 * (148028511486705879760265312282022120100000000 : Int) = (135496229499917083940321986706425288509025201 : Int) * 37007127871676469940066328070505530025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G027082P00LogArgument / pow2z (2 : Int)) = N3.frac (135496229499917083940321986706425288509025201) (148028511486705879760265312282022120100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (135496229499917083940321986706425288509025201 : Int) * 3 ≤ (4 : Int) * 148028511486705879760265312282022120100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185625357447072267220095289008812614872924397 rfl
  have hBridge42 : (q11EdgeS004G027082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (148028511486705879760265312282022120100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148028511486705879760265312282022120099999999 rfl
  have hInt45 : (2 : Int) * 148028511486705879760265312282022120100000000 ≤ (135496229499917083940321986706425288509025201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110431665526339492300435335555231625327075603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G027082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G027082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G027082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 135496229499917083940321986706425288509025201 : Int) - (Nat.log2 37007127871676469940066328070505530025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G027082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G027082P00LogDown_exact : rdn (q11EdgeS004G027082P00LogArgument / pow2z q11EdgeS004G027082P00LogK) = q11EdgeS004G027082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G027082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G027082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G027082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P00LogArgument = N3.frac (135496229499917083940321986706425288509025201) (37007127871676469940066328070505530025000000) := rfl
  have hInt10 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (148028511486705879760265312282022120100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (135496229499917083940321986706425288509025201 : Int) * 1 * (148028511486705879760265312282022120100000000 : Int) = (135496229499917083940321986706425288509025201 : Int) * 37007127871676469940066328070505530025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P00LogArgument / pow2z q11EdgeS004G027082P00LogK) = N3.frac (135496229499917083940321986706425288509025201) (148028511486705879760265312282022120100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (148028511486705879760265312282022120100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1006425575442 : Int) * 148028511486705879760265312282022120100000000 ≤ (135496229499917083940321986706425288509025201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133631449524777725117959593673392234315582976 rfl
  have hInt18 : (135496229499917083940321986706425288509025201 : Int) * 1099511627776 < ((1006425575442 : Int)+1) * 148028511486705879760265312282022120100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14397061961928154642305718608629885784417023 rfl
  have hBridge19 : (rdn (q11EdgeS004G027082P00LogArgument / pow2z q11EdgeS004G027082P00LogK)) = N3.frac (1006425575442) 1099511627776 := root129_rdn_cert (1006425575442 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G027082P00LogDown = N3.frac (503212787721) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1006425575442 : Int) * 549755813888 = (503212787721 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G027082P00LogArgument / pow2z q11EdgeS004G027082P00LogK)) = q11EdgeS004G027082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G027082P00LogUp_exact : rup (q11EdgeS004G027082P00LogArgument / pow2z q11EdgeS004G027082P00LogK) = q11EdgeS004G027082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G027082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G027082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G027082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P00LogArgument = N3.frac (135496229499917083940321986706425288509025201) (37007127871676469940066328070505530025000000) := rfl
  have hInt10 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (148028511486705879760265312282022120100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (135496229499917083940321986706425288509025201 : Int) * 1 * (148028511486705879760265312282022120100000000 : Int) = (135496229499917083940321986706425288509025201 : Int) * 37007127871676469940066328070505530025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P00LogArgument / pow2z q11EdgeS004G027082P00LogK) = N3.frac (135496229499917083940321986706425288509025201) (148028511486705879760265312282022120100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (148028511486705879760265312282022120100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1006425575443 : Int)-1) * 148028511486705879760265312282022120100000000 < (135496229499917083940321986706425288509025201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133631449524777725117959593673392234315582975 rfl
  have hInt18 : (135496229499917083940321986706425288509025201 : Int) * 1099511627776 ≤ (1006425575443 : Int) * 148028511486705879760265312282022120100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14397061961928154642305718608629885784417024 rfl
  have hBridge19 : (rup (q11EdgeS004G027082P00LogArgument / pow2z q11EdgeS004G027082P00LogK)) = N3.frac (1006425575443) 1099511627776 := root129_rup_cert (1006425575443 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G027082P00LogUp = N3.frac (1006425575443) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1006425575443 : Int) * 1099511627776 = (1006425575443 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G027082P00LogArgument / pow2z q11EdgeS004G027082P00LogK)) = q11EdgeS004G027082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G027082P00LogY_exact : logCoordinate q11EdgeS004G027082P00LogDown = q11EdgeS004G027082P00LogY := by
  have hBridge1 : q11EdgeS004G027082P00LogDown = N3.frac (503212787721) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((503212787721 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-46543026167 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G027082P00LogDown - (1 : Rat)) = N3.frac (-46543026167) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((503212787721 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1052968601609 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G027082P00LogDown + (1 : Rat)) = N3.frac (1052968601609) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-46543026167 : Int) * 549755813888 * (1052968601609 : Int) = (-46543026167 : Int) * 549755813888 * (1052968601609 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G027082P00LogDown - (1 : Rat)) / (q11EdgeS004G027082P00LogDown + (1 : Rat))) = N3.frac (-46543026167) (1052968601609) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G027082P00LogDown = ((q11EdgeS004G027082P00LogDown - (1 : Rat)) / (q11EdgeS004G027082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G027082P00LogDown = N3.frac (-46543026167) (1052968601609) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G027082P00LogY = N3.frac (-46543026167) (1052968601609) := rfl
  have hInt23 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-46543026167 : Int) * 1052968601609 = (-46543026167 : Int) * 1052968601609 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G027082P00LogDown = q11EdgeS004G027082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G027082P00LogH0 : Rat := ((528138522065101511726910987948209584800120487526667383406608045281495673969311409730268583165155344046302285616555284749828 : Rat) / 527794385017825312846212246773610699378209035532201666160809793668921355798827216933251296827745416939810549854655459646315)
def q11EdgeS004G027082P00LogH1 : Rat := ((158862793050916734698770831116989152846665414401422744371697104010010063559354673444037172550812617 : Rat) / 476029561456235684998750999844210775104467559497037504901510728331102782775392613687844201045925115)
def q11EdgeS004G027082P00LogH2 : Rat := ((85988359169911723784191016697569715487927346884627082056400527359400882208 : Rat) / 429341709219894252206488222168950682332759996507505374893233657159833579915)
def q11EdgeS004G027082P00LogH3 : Rat := ((11080636486600748414002661035097358230837150064205 : Rat) / 77446578196512785835204930560804998823048133226143)
def q11EdgeS004G027082P00LogH4 : Rat := ((1110515265025598268334972 : Rat) / 9978685883769716616499929)
def q11EdgeS004G027082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G027082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G027082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G027082P00LogP1 : Rat := ((2166253284782046711889 : Rat) / 1108742875974412957388881)
def q11EdgeS004G027082P00LogP2 : Rat := ((4692653293829007172353493246528396573948321 : Rat) / 1229310765024012473574681437473095219413462432161)
def q11EdgeS004G027082P00LogP3 : Rat := ((10165475612100377800044369187912407576600399417459861276262288369 : Rat) / 1362989553079029372084089594187145023278603163515890079026138594158201841)
def q11EdgeS004G027082P00LogP4 : Rat := ((22020994936084230324217730178563016458873180303210064689196168992440255462907178719041 : Rat) / 1511204957003922809519844443949875476522119236498531761592097550257469151667913059326489527129921)
def q11EdgeS004G027082P00LogP5 : Rat := ((47703052614461280722738034772537861097240289627996077428997311521929523273355095970343208302683689005378449 : Rat) / 1675537730215318453480038878646383172629235033435560844954951725933083669202626085502385069294429895047017618586207808401)
def q11EdgeS004G027082P00LogP6 : Rat := ((103336894420207550700684570698037396187213601050615419265392066265088064145405904336611794521493547233072542450165392876512680161 : Rat) / 1857740521802572226067773550438181866897116743785643366605950683020686625012904827958634467589480724000466920401176764607438061408930930495789281)
theorem q11EdgeS004G027082P00LogH6_exact : hsum (q11EdgeS004G027082P00LogY ^ 2) 6 0 = q11EdgeS004G027082P00LogH6 := by
  have hBridge1 : q11EdgeS004G027082P00LogY = N3.frac (-46543026167) (1052968601609) := rfl
  have hInt2 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-46543026167 : Int) * (-46543026167 : Int) * (1108742875974412957388881 : Int) = (2166253284782046711889 : Int) * 1052968601609 * 1052968601609 := rfl
  have hBridge6 : (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogY) = N3.frac (2166253284782046711889) (1108742875974412957388881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P00LogY ^ 2) = (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogY) := pow_two q11EdgeS004G027082P00LogY
  have hBridge8 : (q11EdgeS004G027082P00LogY ^ 2) = N3.frac (2166253284782046711889) (1108742875974412957388881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G027082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G027082P00LogH5_exact : hsum (q11EdgeS004G027082P00LogY ^ 2) 5 1 = q11EdgeS004G027082P00LogH5 := by
  have hBridge1 : q11EdgeS004G027082P00LogY = N3.frac (-46543026167) (1052968601609) := rfl
  have hInt2 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-46543026167 : Int) * (-46543026167 : Int) * (1108742875974412957388881 : Int) = (2166253284782046711889 : Int) * 1052968601609 * 1052968601609 := rfl
  have hBridge6 : (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogY) = N3.frac (2166253284782046711889) (1108742875974412957388881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P00LogY ^ 2) = (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogY) := pow_two q11EdgeS004G027082P00LogY
  have hBridge8 : (q11EdgeS004G027082P00LogY ^ 2) = N3.frac (2166253284782046711889) (1108742875974412957388881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2166253284782046711889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1108742875974412957388881 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G027082P00LogY ^ 2) * q11EdgeS004G027082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G027082P00LogY ^ 2) * q11EdgeS004G027082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G027082P00LogY ^ 2) * q11EdgeS004G027082P00LogH6)) = q11EdgeS004G027082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P00LogY ^ 2) 5 0 q11EdgeS004G027082P00LogH6 q11EdgeS004G027082P00LogH5 q11EdgeS004G027082P00LogH6_exact hBridge32
theorem q11EdgeS004G027082P00LogH4_exact : hsum (q11EdgeS004G027082P00LogY ^ 2) 4 2 = q11EdgeS004G027082P00LogH4 := by
  have hBridge1 : q11EdgeS004G027082P00LogY = N3.frac (-46543026167) (1052968601609) := rfl
  have hInt2 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-46543026167 : Int) * (-46543026167 : Int) * (1108742875974412957388881 : Int) = (2166253284782046711889 : Int) * 1052968601609 * 1052968601609 := rfl
  have hBridge6 : (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogY) = N3.frac (2166253284782046711889) (1108742875974412957388881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P00LogY ^ 2) = (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogY) := pow_two q11EdgeS004G027082P00LogY
  have hBridge8 : (q11EdgeS004G027082P00LogY ^ 2) = N3.frac (2166253284782046711889) (1108742875974412957388881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P00LogH4 = N3.frac (1110515265025598268334972) (9978685883769716616499929) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2166253284782046711889 : Int) * (1 : Int) * (1108742875974412957388881 : Int) = (196932116798367882899 : Int) * 1108742875974412957388881 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G027082P00LogY ^ 2) * q11EdgeS004G027082P00LogH5) = N3.frac (196932116798367882899) (1108742875974412957388881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9978685883769716616499929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1108742875974412957388881 + (196932116798367882899 : Int) * 9) * (9978685883769716616499929 : Int) = (1110515265025598268334972 : Int) * 9 * 1108742875974412957388881 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G027082P00LogY ^ 2) * q11EdgeS004G027082P00LogH5)) = N3.frac (1110515265025598268334972) (9978685883769716616499929) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9978685883769716616499929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9978685883769716616499929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1110515265025598268334972 : Int) * 9978685883769716616499929 = (1110515265025598268334972 : Int) * 9978685883769716616499929 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G027082P00LogY ^ 2) * q11EdgeS004G027082P00LogH5)) = q11EdgeS004G027082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P00LogY ^ 2) 4 1 q11EdgeS004G027082P00LogH5 q11EdgeS004G027082P00LogH4 q11EdgeS004G027082P00LogH5_exact hBridge32
theorem q11EdgeS004G027082P00LogH3_exact : hsum (q11EdgeS004G027082P00LogY ^ 2) 3 3 = q11EdgeS004G027082P00LogH3 := by
  have hBridge1 : q11EdgeS004G027082P00LogY = N3.frac (-46543026167) (1052968601609) := rfl
  have hInt2 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-46543026167 : Int) * (-46543026167 : Int) * (1108742875974412957388881 : Int) = (2166253284782046711889 : Int) * 1052968601609 * 1052968601609 := rfl
  have hBridge6 : (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogY) = N3.frac (2166253284782046711889) (1108742875974412957388881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P00LogY ^ 2) = (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogY) := pow_two q11EdgeS004G027082P00LogY
  have hBridge8 : (q11EdgeS004G027082P00LogY ^ 2) = N3.frac (2166253284782046711889) (1108742875974412957388881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P00LogH3 = N3.frac (11080636486600748414002661035097358230837150064205) (77446578196512785835204930560804998823048133226143) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P00LogH4 = N3.frac (1110515265025598268334972) (9978685883769716616499929) := rfl
  have hInt19 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9978685883769716616499929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11063796885216112262172132937257856974721161889449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2166253284782046711889 : Int) * (1110515265025598268334972 : Int) * (11063796885216112262172132937257856974721161889449 : Int) = (2405657340662307404361156834214465159426882108 : Int) * 1108742875974412957388881 * 9978685883769716616499929 := rfl
  have hBridge23 : ((q11EdgeS004G027082P00LogY ^ 2) * q11EdgeS004G027082P00LogH4) = N3.frac (2405657340662307404361156834214465159426882108) (11063796885216112262172132937257856974721161889449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11063796885216112262172132937257856974721161889449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77446578196512785835204930560804998823048133226143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11063796885216112262172132937257856974721161889449 + (2405657340662307404361156834214465159426882108 : Int) * 7) * (77446578196512785835204930560804998823048133226143 : Int) = (11080636486600748414002661035097358230837150064205 : Int) * 7 * 11063796885216112262172132937257856974721161889449 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G027082P00LogY ^ 2) * q11EdgeS004G027082P00LogH4)) = N3.frac (11080636486600748414002661035097358230837150064205) (77446578196512785835204930560804998823048133226143) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77446578196512785835204930560804998823048133226143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77446578196512785835204930560804998823048133226143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11080636486600748414002661035097358230837150064205 : Int) * 77446578196512785835204930560804998823048133226143 = (11080636486600748414002661035097358230837150064205 : Int) * 77446578196512785835204930560804998823048133226143 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G027082P00LogY ^ 2) * q11EdgeS004G027082P00LogH4)) = q11EdgeS004G027082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P00LogY ^ 2) 3 2 q11EdgeS004G027082P00LogH4 q11EdgeS004G027082P00LogH3 q11EdgeS004G027082P00LogH4_exact hBridge32
theorem q11EdgeS004G027082P00LogH2_exact : hsum (q11EdgeS004G027082P00LogY ^ 2) 2 4 = q11EdgeS004G027082P00LogH2 := by
  have hBridge1 : q11EdgeS004G027082P00LogY = N3.frac (-46543026167) (1052968601609) := rfl
  have hInt2 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-46543026167 : Int) * (-46543026167 : Int) * (1108742875974412957388881 : Int) = (2166253284782046711889 : Int) * 1052968601609 * 1052968601609 := rfl
  have hBridge6 : (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogY) = N3.frac (2166253284782046711889) (1108742875974412957388881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P00LogY ^ 2) = (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogY) := pow_two q11EdgeS004G027082P00LogY
  have hBridge8 : (q11EdgeS004G027082P00LogY ^ 2) = N3.frac (2166253284782046711889) (1108742875974412957388881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P00LogH2 = N3.frac (85988359169911723784191016697569715487927346884627082056400527359400882208) (429341709219894252206488222168950682332759996507505374893233657159833579915) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P00LogH3 = N3.frac (11080636486600748414002661035097358230837150064205) (77446578196512785835204930560804998823048133226143) := rfl
  have hInt19 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77446578196512785835204930560804998823048133226143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85868341843978850441297644433790136466551999301501074978646731431966715983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2166253284782046711889 : Int) * (11080636486600748414002661035097358230837150064205 : Int) * (85868341843978850441297644433790136466551999301501074978646731431966715983 : Int) = (24003465186574668578674452755915804275069516625201415550759185486833245 : Int) * 1108742875974412957388881 * 77446578196512785835204930560804998823048133226143 := rfl
  have hBridge23 : ((q11EdgeS004G027082P00LogY ^ 2) * q11EdgeS004G027082P00LogH3) = N3.frac (24003465186574668578674452755915804275069516625201415550759185486833245) (85868341843978850441297644433790136466551999301501074978646731431966715983) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85868341843978850441297644433790136466551999301501074978646731431966715983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (429341709219894252206488222168950682332759996507505374893233657159833579915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 85868341843978850441297644433790136466551999301501074978646731431966715983 + (24003465186574668578674452755915804275069516625201415550759185486833245 : Int) * 5) * (429341709219894252206488222168950682332759996507505374893233657159833579915 : Int) = (85988359169911723784191016697569715487927346884627082056400527359400882208 : Int) * 5 * 85868341843978850441297644433790136466551999301501074978646731431966715983 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G027082P00LogY ^ 2) * q11EdgeS004G027082P00LogH3)) = N3.frac (85988359169911723784191016697569715487927346884627082056400527359400882208) (429341709219894252206488222168950682332759996507505374893233657159833579915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (429341709219894252206488222168950682332759996507505374893233657159833579915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (429341709219894252206488222168950682332759996507505374893233657159833579915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85988359169911723784191016697569715487927346884627082056400527359400882208 : Int) * 429341709219894252206488222168950682332759996507505374893233657159833579915 = (85988359169911723784191016697569715487927346884627082056400527359400882208 : Int) * 429341709219894252206488222168950682332759996507505374893233657159833579915 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G027082P00LogY ^ 2) * q11EdgeS004G027082P00LogH3)) = q11EdgeS004G027082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P00LogY ^ 2) 2 3 q11EdgeS004G027082P00LogH3 q11EdgeS004G027082P00LogH2 q11EdgeS004G027082P00LogH3_exact hBridge32
theorem q11EdgeS004G027082P00LogH1_exact : hsum (q11EdgeS004G027082P00LogY ^ 2) 1 5 = q11EdgeS004G027082P00LogH1 := by
  have hBridge1 : q11EdgeS004G027082P00LogY = N3.frac (-46543026167) (1052968601609) := rfl
  have hInt2 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-46543026167 : Int) * (-46543026167 : Int) * (1108742875974412957388881 : Int) = (2166253284782046711889 : Int) * 1052968601609 * 1052968601609 := rfl
  have hBridge6 : (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogY) = N3.frac (2166253284782046711889) (1108742875974412957388881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P00LogY ^ 2) = (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogY) := pow_two q11EdgeS004G027082P00LogY
  have hBridge8 : (q11EdgeS004G027082P00LogY ^ 2) = N3.frac (2166253284782046711889) (1108742875974412957388881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P00LogH1 = N3.frac (158862793050916734698770831116989152846665414401422744371697104010010063559354673444037172550812617) (476029561456235684998750999844210775104467559497037504901510728331102782775392613687844201045925115) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P00LogH2 = N3.frac (85988359169911723784191016697569715487927346884627082056400527359400882208) (429341709219894252206488222168950682332759996507505374893233657159833579915) := rfl
  have hInt19 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (429341709219894252206488222168950682332759996507505374893233657159833579915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (476029561456235684998750999844210775104467559497037504901510728331102782775392613687844201045925115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2166253284782046711889 : Int) * (85988359169911723784191016697569715487927346884627082056400527359400882208 : Int) * (476029561456235684998750999844210775104467559497037504901510728331102782775392613687844201045925115 : Int) = (186272565504839699187164502252227811842894569076909404526861232975802634223802214755772202170912 : Int) * 1108742875974412957388881 * 429341709219894252206488222168950682332759996507505374893233657159833579915 := rfl
  have hBridge23 : ((q11EdgeS004G027082P00LogY ^ 2) * q11EdgeS004G027082P00LogH2) = N3.frac (186272565504839699187164502252227811842894569076909404526861232975802634223802214755772202170912) (476029561456235684998750999844210775104467559497037504901510728331102782775392613687844201045925115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (476029561456235684998750999844210775104467559497037504901510728331102782775392613687844201045925115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (476029561456235684998750999844210775104467559497037504901510728331102782775392613687844201045925115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 476029561456235684998750999844210775104467559497037504901510728331102782775392613687844201045925115 + (186272565504839699187164502252227811842894569076909404526861232975802634223802214755772202170912 : Int) * 3) * (476029561456235684998750999844210775104467559497037504901510728331102782775392613687844201045925115 : Int) = (158862793050916734698770831116989152846665414401422744371697104010010063559354673444037172550812617 : Int) * 3 * 476029561456235684998750999844210775104467559497037504901510728331102782775392613687844201045925115 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G027082P00LogY ^ 2) * q11EdgeS004G027082P00LogH2)) = N3.frac (158862793050916734698770831116989152846665414401422744371697104010010063559354673444037172550812617) (476029561456235684998750999844210775104467559497037504901510728331102782775392613687844201045925115) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (476029561456235684998750999844210775104467559497037504901510728331102782775392613687844201045925115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (476029561456235684998750999844210775104467559497037504901510728331102782775392613687844201045925115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (158862793050916734698770831116989152846665414401422744371697104010010063559354673444037172550812617 : Int) * 476029561456235684998750999844210775104467559497037504901510728331102782775392613687844201045925115 = (158862793050916734698770831116989152846665414401422744371697104010010063559354673444037172550812617 : Int) * 476029561456235684998750999844210775104467559497037504901510728331102782775392613687844201045925115 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G027082P00LogY ^ 2) * q11EdgeS004G027082P00LogH2)) = q11EdgeS004G027082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P00LogY ^ 2) 1 4 q11EdgeS004G027082P00LogH2 q11EdgeS004G027082P00LogH1 q11EdgeS004G027082P00LogH2_exact hBridge32
theorem q11EdgeS004G027082P00LogH0_exact : hsum (q11EdgeS004G027082P00LogY ^ 2) 0 6 = q11EdgeS004G027082P00LogH0 := by
  have hBridge1 : q11EdgeS004G027082P00LogY = N3.frac (-46543026167) (1052968601609) := rfl
  have hInt2 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-46543026167 : Int) * (-46543026167 : Int) * (1108742875974412957388881 : Int) = (2166253284782046711889 : Int) * 1052968601609 * 1052968601609 := rfl
  have hBridge6 : (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogY) = N3.frac (2166253284782046711889) (1108742875974412957388881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P00LogY ^ 2) = (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogY) := pow_two q11EdgeS004G027082P00LogY
  have hBridge8 : (q11EdgeS004G027082P00LogY ^ 2) = N3.frac (2166253284782046711889) (1108742875974412957388881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P00LogH0 = N3.frac (528138522065101511726910987948209584800120487526667383406608045281495673969311409730268583165155344046302285616555284749828) (527794385017825312846212246773610699378209035532201666160809793668921355798827216933251296827745416939810549854655459646315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P00LogH1 = N3.frac (158862793050916734698770831116989152846665414401422744371697104010010063559354673444037172550812617) (476029561456235684998750999844210775104467559497037504901510728331102782775392613687844201045925115) := rfl
  have hInt19 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (476029561456235684998750999844210775104467559497037504901510728331102782775392613687844201045925115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (527794385017825312846212246773610699378209035532201666160809793668921355798827216933251296827745416939810549854655459646315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2166253284782046711889 : Int) * (158862793050916734698770831116989152846665414401422744371697104010010063559354673444037172550812617 : Int) * (527794385017825312846212246773610699378209035532201666160809793668921355798827216933251296827745416939810549854655459646315 : Int) = (344137047276198880698741174598885421911451994465717245798251612574318170484192797017286337409927106491735761899825103513 : Int) * 1108742875974412957388881 * 476029561456235684998750999844210775104467559497037504901510728331102782775392613687844201045925115 := rfl
  have hBridge23 : ((q11EdgeS004G027082P00LogY ^ 2) * q11EdgeS004G027082P00LogH1) = N3.frac (344137047276198880698741174598885421911451994465717245798251612574318170484192797017286337409927106491735761899825103513) (527794385017825312846212246773610699378209035532201666160809793668921355798827216933251296827745416939810549854655459646315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (527794385017825312846212246773610699378209035532201666160809793668921355798827216933251296827745416939810549854655459646315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (527794385017825312846212246773610699378209035532201666160809793668921355798827216933251296827745416939810549854655459646315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 527794385017825312846212246773610699378209035532201666160809793668921355798827216933251296827745416939810549854655459646315 + (344137047276198880698741174598885421911451994465717245798251612574318170484192797017286337409927106491735761899825103513 : Int) * 1) * (527794385017825312846212246773610699378209035532201666160809793668921355798827216933251296827745416939810549854655459646315 : Int) = (528138522065101511726910987948209584800120487526667383406608045281495673969311409730268583165155344046302285616555284749828 : Int) * 1 * 527794385017825312846212246773610699378209035532201666160809793668921355798827216933251296827745416939810549854655459646315 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G027082P00LogY ^ 2) * q11EdgeS004G027082P00LogH1)) = N3.frac (528138522065101511726910987948209584800120487526667383406608045281495673969311409730268583165155344046302285616555284749828) (527794385017825312846212246773610699378209035532201666160809793668921355798827216933251296827745416939810549854655459646315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (527794385017825312846212246773610699378209035532201666160809793668921355798827216933251296827745416939810549854655459646315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (527794385017825312846212246773610699378209035532201666160809793668921355798827216933251296827745416939810549854655459646315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (528138522065101511726910987948209584800120487526667383406608045281495673969311409730268583165155344046302285616555284749828 : Int) * 527794385017825312846212246773610699378209035532201666160809793668921355798827216933251296827745416939810549854655459646315 = (528138522065101511726910987948209584800120487526667383406608045281495673969311409730268583165155344046302285616555284749828 : Int) * 527794385017825312846212246773610699378209035532201666160809793668921355798827216933251296827745416939810549854655459646315 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G027082P00LogY ^ 2) * q11EdgeS004G027082P00LogH1)) = q11EdgeS004G027082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P00LogY ^ 2) 0 5 q11EdgeS004G027082P00LogH1 q11EdgeS004G027082P00LogH0 q11EdgeS004G027082P00LogH1_exact hBridge32
theorem q11EdgeS004G027082P00LogP0_exact : (q11EdgeS004G027082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G027082P00LogP0 := by
  have hBridge1 : q11EdgeS004G027082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G027082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G027082P00LogP1_exact : (q11EdgeS004G027082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G027082P00LogP1 := by
  have hBridge1 : q11EdgeS004G027082P00LogP1 = N3.frac (2166253284782046711889) (1108742875974412957388881) := rfl
  have hBridge2 : q11EdgeS004G027082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G027082P00LogY = N3.frac (-46543026167) (1052968601609) := rfl
  have hInt4 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-46543026167 : Int) * (-46543026167 : Int) * (1108742875974412957388881 : Int) = (2166253284782046711889 : Int) * 1052968601609 * 1052968601609 := rfl
  have hBridge8 : (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogY) = N3.frac (2166253284782046711889) (1108742875974412957388881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P00LogY ^ 2) = (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogY) := pow_two q11EdgeS004G027082P00LogY
  have hBridge10 : (q11EdgeS004G027082P00LogY ^ 2) = N3.frac (2166253284782046711889) (1108742875974412957388881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2166253284782046711889 : Int) * (1108742875974412957388881 : Int) = (2166253284782046711889 : Int) * 1 * 1108742875974412957388881 := rfl
  have hBridge15 : (q11EdgeS004G027082P00LogP0 * (q11EdgeS004G027082P00LogY ^ 2)) = N3.frac (2166253284782046711889) (1108742875974412957388881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2166253284782046711889 : Int) * 1108742875974412957388881 = (2166253284782046711889 : Int) * 1108742875974412957388881 := rfl
  have hBridge19 : (q11EdgeS004G027082P00LogP0 * (q11EdgeS004G027082P00LogY ^ 2)) = q11EdgeS004G027082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P00LogY ^ 2) 0 q11EdgeS004G027082P00LogP0 q11EdgeS004G027082P00LogP1 q11EdgeS004G027082P00LogP0_exact hBridge19
theorem q11EdgeS004G027082P00LogP2_exact : (q11EdgeS004G027082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G027082P00LogP2 := by
  have hBridge1 : q11EdgeS004G027082P00LogP2 = N3.frac (4692653293829007172353493246528396573948321) (1229310765024012473574681437473095219413462432161) := rfl
  have hBridge2 : q11EdgeS004G027082P00LogP1 = N3.frac (2166253284782046711889) (1108742875974412957388881) := rfl
  have hBridge3 : q11EdgeS004G027082P00LogY = N3.frac (-46543026167) (1052968601609) := rfl
  have hInt4 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-46543026167 : Int) * (-46543026167 : Int) * (1108742875974412957388881 : Int) = (2166253284782046711889 : Int) * 1052968601609 * 1052968601609 := rfl
  have hBridge8 : (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogY) = N3.frac (2166253284782046711889) (1108742875974412957388881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P00LogY ^ 2) = (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogY) := pow_two q11EdgeS004G027082P00LogY
  have hBridge10 : (q11EdgeS004G027082P00LogY ^ 2) = N3.frac (2166253284782046711889) (1108742875974412957388881) := hBridge9.trans hBridge8
  have hInt11 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1229310765024012473574681437473095219413462432161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2166253284782046711889 : Int) * (2166253284782046711889 : Int) * (1229310765024012473574681437473095219413462432161 : Int) = (4692653293829007172353493246528396573948321 : Int) * 1108742875974412957388881 * 1108742875974412957388881 := rfl
  have hBridge15 : (q11EdgeS004G027082P00LogP1 * (q11EdgeS004G027082P00LogY ^ 2)) = N3.frac (4692653293829007172353493246528396573948321) (1229310765024012473574681437473095219413462432161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1229310765024012473574681437473095219413462432161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1229310765024012473574681437473095219413462432161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4692653293829007172353493246528396573948321 : Int) * 1229310765024012473574681437473095219413462432161 = (4692653293829007172353493246528396573948321 : Int) * 1229310765024012473574681437473095219413462432161 := rfl
  have hBridge19 : (q11EdgeS004G027082P00LogP1 * (q11EdgeS004G027082P00LogY ^ 2)) = q11EdgeS004G027082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P00LogY ^ 2) 1 q11EdgeS004G027082P00LogP1 q11EdgeS004G027082P00LogP2 q11EdgeS004G027082P00LogP1_exact hBridge19
theorem q11EdgeS004G027082P00LogP3_exact : (q11EdgeS004G027082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G027082P00LogP3 := by
  have hBridge1 : q11EdgeS004G027082P00LogP3 = N3.frac (10165475612100377800044369187912407576600399417459861276262288369) (1362989553079029372084089594187145023278603163515890079026138594158201841) := rfl
  have hBridge2 : q11EdgeS004G027082P00LogP2 = N3.frac (4692653293829007172353493246528396573948321) (1229310765024012473574681437473095219413462432161) := rfl
  have hBridge3 : q11EdgeS004G027082P00LogY = N3.frac (-46543026167) (1052968601609) := rfl
  have hInt4 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-46543026167 : Int) * (-46543026167 : Int) * (1108742875974412957388881 : Int) = (2166253284782046711889 : Int) * 1052968601609 * 1052968601609 := rfl
  have hBridge8 : (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogY) = N3.frac (2166253284782046711889) (1108742875974412957388881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P00LogY ^ 2) = (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogY) := pow_two q11EdgeS004G027082P00LogY
  have hBridge10 : (q11EdgeS004G027082P00LogY ^ 2) = N3.frac (2166253284782046711889) (1108742875974412957388881) := hBridge9.trans hBridge8
  have hInt11 : (1229310765024012473574681437473095219413462432161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1362989553079029372084089594187145023278603163515890079026138594158201841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4692653293829007172353493246528396573948321 : Int) * (2166253284782046711889 : Int) * (1362989553079029372084089594187145023278603163515890079026138594158201841 : Int) = (10165475612100377800044369187912407576600399417459861276262288369 : Int) * 1229310765024012473574681437473095219413462432161 * 1108742875974412957388881 := rfl
  have hBridge15 : (q11EdgeS004G027082P00LogP2 * (q11EdgeS004G027082P00LogY ^ 2)) = N3.frac (10165475612100377800044369187912407576600399417459861276262288369) (1362989553079029372084089594187145023278603163515890079026138594158201841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1362989553079029372084089594187145023278603163515890079026138594158201841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1362989553079029372084089594187145023278603163515890079026138594158201841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10165475612100377800044369187912407576600399417459861276262288369 : Int) * 1362989553079029372084089594187145023278603163515890079026138594158201841 = (10165475612100377800044369187912407576600399417459861276262288369 : Int) * 1362989553079029372084089594187145023278603163515890079026138594158201841 := rfl
  have hBridge19 : (q11EdgeS004G027082P00LogP2 * (q11EdgeS004G027082P00LogY ^ 2)) = q11EdgeS004G027082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P00LogY ^ 2) 2 q11EdgeS004G027082P00LogP2 q11EdgeS004G027082P00LogP3 q11EdgeS004G027082P00LogP2_exact hBridge19
theorem q11EdgeS004G027082P00LogP4_exact : (q11EdgeS004G027082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G027082P00LogP4 := by
  have hBridge1 : q11EdgeS004G027082P00LogP4 = N3.frac (22020994936084230324217730178563016458873180303210064689196168992440255462907178719041) (1511204957003922809519844443949875476522119236498531761592097550257469151667913059326489527129921) := rfl
  have hBridge2 : q11EdgeS004G027082P00LogP3 = N3.frac (10165475612100377800044369187912407576600399417459861276262288369) (1362989553079029372084089594187145023278603163515890079026138594158201841) := rfl
  have hBridge3 : q11EdgeS004G027082P00LogY = N3.frac (-46543026167) (1052968601609) := rfl
  have hInt4 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-46543026167 : Int) * (-46543026167 : Int) * (1108742875974412957388881 : Int) = (2166253284782046711889 : Int) * 1052968601609 * 1052968601609 := rfl
  have hBridge8 : (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogY) = N3.frac (2166253284782046711889) (1108742875974412957388881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P00LogY ^ 2) = (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogY) := pow_two q11EdgeS004G027082P00LogY
  have hBridge10 : (q11EdgeS004G027082P00LogY ^ 2) = N3.frac (2166253284782046711889) (1108742875974412957388881) := hBridge9.trans hBridge8
  have hInt11 : (1362989553079029372084089594187145023278603163515890079026138594158201841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1511204957003922809519844443949875476522119236498531761592097550257469151667913059326489527129921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10165475612100377800044369187912407576600399417459861276262288369 : Int) * (2166253284782046711889 : Int) * (1511204957003922809519844443949875476522119236498531761592097550257469151667913059326489527129921 : Int) = (22020994936084230324217730178563016458873180303210064689196168992440255462907178719041 : Int) * 1362989553079029372084089594187145023278603163515890079026138594158201841 * 1108742875974412957388881 := rfl
  have hBridge15 : (q11EdgeS004G027082P00LogP3 * (q11EdgeS004G027082P00LogY ^ 2)) = N3.frac (22020994936084230324217730178563016458873180303210064689196168992440255462907178719041) (1511204957003922809519844443949875476522119236498531761592097550257469151667913059326489527129921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1511204957003922809519844443949875476522119236498531761592097550257469151667913059326489527129921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1511204957003922809519844443949875476522119236498531761592097550257469151667913059326489527129921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22020994936084230324217730178563016458873180303210064689196168992440255462907178719041 : Int) * 1511204957003922809519844443949875476522119236498531761592097550257469151667913059326489527129921 = (22020994936084230324217730178563016458873180303210064689196168992440255462907178719041 : Int) * 1511204957003922809519844443949875476522119236498531761592097550257469151667913059326489527129921 := rfl
  have hBridge19 : (q11EdgeS004G027082P00LogP3 * (q11EdgeS004G027082P00LogY ^ 2)) = q11EdgeS004G027082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P00LogY ^ 2) 3 q11EdgeS004G027082P00LogP3 q11EdgeS004G027082P00LogP4 q11EdgeS004G027082P00LogP3_exact hBridge19
theorem q11EdgeS004G027082P00LogP5_exact : (q11EdgeS004G027082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G027082P00LogP5 := by
  have hBridge1 : q11EdgeS004G027082P00LogP5 = N3.frac (47703052614461280722738034772537861097240289627996077428997311521929523273355095970343208302683689005378449) (1675537730215318453480038878646383172629235033435560844954951725933083669202626085502385069294429895047017618586207808401) := rfl
  have hBridge2 : q11EdgeS004G027082P00LogP4 = N3.frac (22020994936084230324217730178563016458873180303210064689196168992440255462907178719041) (1511204957003922809519844443949875476522119236498531761592097550257469151667913059326489527129921) := rfl
  have hBridge3 : q11EdgeS004G027082P00LogY = N3.frac (-46543026167) (1052968601609) := rfl
  have hInt4 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-46543026167 : Int) * (-46543026167 : Int) * (1108742875974412957388881 : Int) = (2166253284782046711889 : Int) * 1052968601609 * 1052968601609 := rfl
  have hBridge8 : (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogY) = N3.frac (2166253284782046711889) (1108742875974412957388881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P00LogY ^ 2) = (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogY) := pow_two q11EdgeS004G027082P00LogY
  have hBridge10 : (q11EdgeS004G027082P00LogY ^ 2) = N3.frac (2166253284782046711889) (1108742875974412957388881) := hBridge9.trans hBridge8
  have hInt11 : (1511204957003922809519844443949875476522119236498531761592097550257469151667913059326489527129921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1675537730215318453480038878646383172629235033435560844954951725933083669202626085502385069294429895047017618586207808401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22020994936084230324217730178563016458873180303210064689196168992440255462907178719041 : Int) * (2166253284782046711889 : Int) * (1675537730215318453480038878646383172629235033435560844954951725933083669202626085502385069294429895047017618586207808401 : Int) = (47703052614461280722738034772537861097240289627996077428997311521929523273355095970343208302683689005378449 : Int) * 1511204957003922809519844443949875476522119236498531761592097550257469151667913059326489527129921 * 1108742875974412957388881 := rfl
  have hBridge15 : (q11EdgeS004G027082P00LogP4 * (q11EdgeS004G027082P00LogY ^ 2)) = N3.frac (47703052614461280722738034772537861097240289627996077428997311521929523273355095970343208302683689005378449) (1675537730215318453480038878646383172629235033435560844954951725933083669202626085502385069294429895047017618586207808401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1675537730215318453480038878646383172629235033435560844954951725933083669202626085502385069294429895047017618586207808401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1675537730215318453480038878646383172629235033435560844954951725933083669202626085502385069294429895047017618586207808401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47703052614461280722738034772537861097240289627996077428997311521929523273355095970343208302683689005378449 : Int) * 1675537730215318453480038878646383172629235033435560844954951725933083669202626085502385069294429895047017618586207808401 = (47703052614461280722738034772537861097240289627996077428997311521929523273355095970343208302683689005378449 : Int) * 1675537730215318453480038878646383172629235033435560844954951725933083669202626085502385069294429895047017618586207808401 := rfl
  have hBridge19 : (q11EdgeS004G027082P00LogP4 * (q11EdgeS004G027082P00LogY ^ 2)) = q11EdgeS004G027082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P00LogY ^ 2) 4 q11EdgeS004G027082P00LogP4 q11EdgeS004G027082P00LogP5 q11EdgeS004G027082P00LogP4_exact hBridge19
theorem q11EdgeS004G027082P00LogP6_exact : (q11EdgeS004G027082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G027082P00LogP6 := by
  have hBridge1 : q11EdgeS004G027082P00LogP6 = N3.frac (103336894420207550700684570698037396187213601050615419265392066265088064145405904336611794521493547233072542450165392876512680161) (1857740521802572226067773550438181866897116743785643366605950683020686625012904827958634467589480724000466920401176764607438061408930930495789281) := rfl
  have hBridge2 : q11EdgeS004G027082P00LogP5 = N3.frac (47703052614461280722738034772537861097240289627996077428997311521929523273355095970343208302683689005378449) (1675537730215318453480038878646383172629235033435560844954951725933083669202626085502385069294429895047017618586207808401) := rfl
  have hBridge3 : q11EdgeS004G027082P00LogY = N3.frac (-46543026167) (1052968601609) := rfl
  have hInt4 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-46543026167 : Int) * (-46543026167 : Int) * (1108742875974412957388881 : Int) = (2166253284782046711889 : Int) * 1052968601609 * 1052968601609 := rfl
  have hBridge8 : (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogY) = N3.frac (2166253284782046711889) (1108742875974412957388881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P00LogY ^ 2) = (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogY) := pow_two q11EdgeS004G027082P00LogY
  have hBridge10 : (q11EdgeS004G027082P00LogY ^ 2) = N3.frac (2166253284782046711889) (1108742875974412957388881) := hBridge9.trans hBridge8
  have hInt11 : (1675537730215318453480038878646383172629235033435560844954951725933083669202626085502385069294429895047017618586207808401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1857740521802572226067773550438181866897116743785643366605950683020686625012904827958634467589480724000466920401176764607438061408930930495789281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47703052614461280722738034772537861097240289627996077428997311521929523273355095970343208302683689005378449 : Int) * (2166253284782046711889 : Int) * (1857740521802572226067773550438181866897116743785643366605950683020686625012904827958634467589480724000466920401176764607438061408930930495789281 : Int) = (103336894420207550700684570698037396187213601050615419265392066265088064145405904336611794521493547233072542450165392876512680161 : Int) * 1675537730215318453480038878646383172629235033435560844954951725933083669202626085502385069294429895047017618586207808401 * 1108742875974412957388881 := rfl
  have hBridge15 : (q11EdgeS004G027082P00LogP5 * (q11EdgeS004G027082P00LogY ^ 2)) = N3.frac (103336894420207550700684570698037396187213601050615419265392066265088064145405904336611794521493547233072542450165392876512680161) (1857740521802572226067773550438181866897116743785643366605950683020686625012904827958634467589480724000466920401176764607438061408930930495789281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1857740521802572226067773550438181866897116743785643366605950683020686625012904827958634467589480724000466920401176764607438061408930930495789281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1857740521802572226067773550438181866897116743785643366605950683020686625012904827958634467589480724000466920401176764607438061408930930495789281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103336894420207550700684570698037396187213601050615419265392066265088064145405904336611794521493547233072542450165392876512680161 : Int) * 1857740521802572226067773550438181866897116743785643366605950683020686625012904827958634467589480724000466920401176764607438061408930930495789281 = (103336894420207550700684570698037396187213601050615419265392066265088064145405904336611794521493547233072542450165392876512680161 : Int) * 1857740521802572226067773550438181866897116743785643366605950683020686625012904827958634467589480724000466920401176764607438061408930930495789281 := rfl
  have hBridge19 : (q11EdgeS004G027082P00LogP5 * (q11EdgeS004G027082P00LogY ^ 2)) = q11EdgeS004G027082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P00LogY ^ 2) 5 q11EdgeS004G027082P00LogP5 q11EdgeS004G027082P00LogP6 q11EdgeS004G027082P00LogP5_exact hBridge19
def q11EdgeS004G027082P00LogPositive : QI := ⟨((713491387889 : Rat) / 549755813888), ((356745693945 : Rat) / 274877906944)⟩
theorem q11EdgeS004G027082P00LogPositive_exact : logPos q11EdgeS004G027082P00LogArgument q11EdgeS004G027082P00LogK = q11EdgeS004G027082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G027082P00LogArgument q11EdgeS004G027082P00LogK q11EdgeS004G027082P00LogDown q11EdgeS004G027082P00LogUp q11EdgeS004G027082P00LogY q11EdgeS004G027082P00LogH0 q11EdgeS004G027082P00LogP6 q11EdgeS004G027082P00LogPositive
    q11EdgeS004G027082P00LogDown_exact q11EdgeS004G027082P00LogUp_exact q11EdgeS004G027082P00LogY_exact q11EdgeS004G027082P00LogH0_exact q11EdgeS004G027082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P00LogDown = N3.frac (503212787721) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G027082P00LogUp = N3.frac (1006425575443) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G027082P00LogY = N3.frac (-46543026167) (1052968601609) := rfl
  have hBridge7 : q11EdgeS004G027082P00LogH0 = N3.frac (528138522065101511726910987948209584800120487526667383406608045281495673969311409730268583165155344046302285616555284749828) (527794385017825312846212246773610699378209035532201666160809793668921355798827216933251296827745416939810549854655459646315) := rfl
  have hBridge8 : q11EdgeS004G027082P00LogP6 = N3.frac (103336894420207550700684570698037396187213601050615419265392066265088064145405904336611794521493547233072542450165392876512680161) (1857740521802572226067773550438181866897116743785643366605950683020686625012904827958634467589480724000466920401176764607438061408930930495789281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (503212787721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 503212787720 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G027082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1052968601609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1052968601608 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-46543026167 : Int) * 1 < (0 : Int) * 1052968601609 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46543026166 rfl
  have hBridge16 : q11EdgeS004G027082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G027082P00LogY) = N3.frac (46543026167) (1052968601609) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-46543026167) (1052968601609))
  have hInt18 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (527794385017825312846212246773610699378209035532201666160809793668921355798827216933251296827745416939810549854655459646315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (555750915529301660205919053157618880128033253951230981506327744158595941538887437736414903514496869427370974801841937542277435279920835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-46543026167 : Int) * (528138522065101511726910987948209584800120487526667383406608045281495673969311409730268583165155344046302285616555284749828 : Int) * (555750915529301660205919053157618880128033253951230981506327744158595941538887437736414903514496869427370974801841937542277435279920835 : Int) = (-24581165052276726537816875470153340346152213315706477136199179852249374034450961698047549078193840860566934939043240346513380652749276 : Int) * 1052968601609 * 527794385017825312846212246773610699378209035532201666160809793668921355798827216933251296827745416939810549854655459646315 := rfl
  have hBridge22 : (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogH0) = N3.frac (-24581165052276726537816875470153340346152213315706477136199179852249374034450961698047549078193840860566934939043240346513380652749276) (555750915529301660205919053157618880128033253951230981506327744158595941538887437736414903514496869427370974801841937542277435279920835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (555750915529301660205919053157618880128033253951230981506327744158595941538887437736414903514496869427370974801841937542277435279920835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (555750915529301660205919053157618880128033253951230981506327744158595941538887437736414903514496869427370974801841937542277435279920835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-24581165052276726537816875470153340346152213315706477136199179852249374034450961698047549078193840860566934939043240346513380652749276 : Int) * (555750915529301660205919053157618880128033253951230981506327744158595941538887437736414903514496869427370974801841937542277435279920835 : Int) = (-49162330104553453075633750940306680692304426631412954272398359704498748068901923396095098156387681721133869878086480693026761305498552 : Int) * 1 * 555750915529301660205919053157618880128033253951230981506327744158595941538887437736414903514496869427370974801841937542277435279920835 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogH0)) = N3.frac (-49162330104553453075633750940306680692304426631412954272398359704498748068901923396095098156387681721133869878086480693026761305498552) (555750915529301660205919053157618880128033253951230981506327744158595941538887437736414903514496869427370974801841937542277435279920835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1857740521802572226067773550438181866897116743785643366605950683020686625012904827958634467589480724000466920401176764607438061408930930495789281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1956142439394828452861805732264969389587077985577988436585454819238310815558848158274608061434883751029232537437889811106717019361843870187818412277301553129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46543026167 : Int) * (103336894420207550700684570698037396187213601050615419265392066265088064145405904336611794521493547233072542450165392876512680161 : Int) * (1956142439394828452861805732264969389587077985577988436585454819238310815558848158274608061434883751029232537437889811106717019361843870187818412277301553129 : Int) = (4809611781016236325832941158811915986286028664517092150322818857690191728079001498375221528534701412790545791067266174129365072440724772887 : Int) * 1052968601609 * 1857740521802572226067773550438181866897116743785643366605950683020686625012904827958634467589480724000466920401176764607438061408930930495789281 := rfl
  have hBridge32 : ((-q11EdgeS004G027082P00LogY) * q11EdgeS004G027082P00LogP6) = N3.frac (4809611781016236325832941158811915986286028664517092150322818857690191728079001498375221528534701412790545791067266174129365072440724772887) (1956142439394828452861805732264969389587077985577988436585454819238310815558848158274608061434883751029232537437889811106717019361843870187818412277301553129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1052968601609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-46543026167 : Int) * (-46543026167 : Int) * (1108742875974412957388881 : Int) = (2166253284782046711889 : Int) * 1052968601609 * 1052968601609 := rfl
  have hBridge37 : (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogY) = N3.frac (2166253284782046711889) (1108742875974412957388881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G027082P00LogY ^ 2) = (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogY) := pow_two q11EdgeS004G027082P00LogY
  have hBridge39 : (q11EdgeS004G027082P00LogY ^ 2) = N3.frac (2166253284782046711889) (1108742875974412957388881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1108742875974412957388881 - (2166253284782046711889 : Int) * 1) * (1108742875974412957388881 : Int) = (1106576622689630910676992 : Int) * 1 * 1108742875974412957388881 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G027082P00LogY ^ 2)) = N3.frac (1106576622689630910676992) (1108742875974412957388881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1956142439394828452861805732264969389587077985577988436585454819238310815558848158274608061434883751029232537437889811106717019361843870187818412277301553129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1108742875974412957388881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1952320543374872962399054252847390690466839996927557278048579786702390688397724057612010343014458755862955302388903680987379055731336349736186557568361955328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1106576622689630910676992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4809611781016236325832941158811915986286028664517092150322818857690191728079001498375221528534701412790545791067266174129365072440724772887 : Int) * 1108742875974412957388881 * (1952320543374872962399054252847390690466839996927557278048579786702390688397724057612010343014458755862955302388903680987379055731336349736186557568361955328 : Int) = (4809611781016236325832941158811915986286028664517092150322818857690191728079001498375221528534701412790545791067266174129365072440724772887 : Int) * 1956142439394828452861805732264969389587077985577988436585454819238310815558848158274608061434883751029232537437889811106717019361843870187818412277301553129 * (1106576622689630910676992 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G027082P00LogY) * q11EdgeS004G027082P00LogP6) / ((1 : Rat) - (q11EdgeS004G027082P00LogY ^ 2))) = N3.frac (4809611781016236325832941158811915986286028664517092150322818857690191728079001498375221528534701412790545791067266174129365072440724772887) (1952320543374872962399054252847390690466839996927557278048579786702390688397724057612010343014458755862955302388903680987379055731336349736186557568361955328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1952320543374872962399054252847390690466839996927557278048579786702390688397724057612010343014458755862955302388903680987379055731336349736186557568361955328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (976160271687436481199527126423695345233419998463778639024289893351195344198862028806005171507229377931477651194451840493689527865668174868093278784180977664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4809611781016236325832941158811915986286028664517092150322818857690191728079001498375221528534701412790545791067266174129365072440724772887 : Int) * (976160271687436481199527126423695345233419998463778639024289893351195344198862028806005171507229377931477651194451840493689527865668174868093278784180977664 : Int) = (4809611781016236325832941158811915986286028664517092150322818857690191728079001498375221528534701412790545791067266174129365072440724772887 : Int) * 1 * 1952320543374872962399054252847390690466839996927557278048579786702390688397724057612010343014458755862955302388903680987379055731336349736186557568361955328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G027082P00LogY) * q11EdgeS004G027082P00LogP6) / ((1 : Rat) - (q11EdgeS004G027082P00LogY ^ 2)))) = N3.frac (4809611781016236325832941158811915986286028664517092150322818857690191728079001498375221528534701412790545791067266174129365072440724772887) (976160271687436481199527126423695345233419998463778639024289893351195344198862028806005171507229377931477651194451840493689527865668174868093278784180977664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G027082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G027082P00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G027082P00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G027082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1006425575443 : Int) * 549755813888 - (503212787721 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G027082P00LogUp - q11EdgeS004G027082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1006425575442 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (503212787721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1006425575442 : Int) = (1 : Int) * 1099511627776 * (503212787721 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G027082P00LogUp - q11EdgeS004G027082P00LogDown) / q11EdgeS004G027082P00LogDown) = N3.frac (1) (1006425575442) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (555750915529301660205919053157618880128033253951230981506327744158595941538887437736414903514496869427370974801841937542277435279920835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (976160271687436481199527126423695345233419998463778639024289893351195344198862028806005171507229377931477651194451840493689527865668174868093278784180977664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1626933786145727468665878544039492242055699997439631065040483155585325573664770048010008619178715629885796085324086400822815879776113624780155464640301629440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-49162330104553453075633750940306680692304426631412954272398359704498748068901923396095098156387681721133869878086480693026761305498552 : Int) * 976160271687436481199527126423695345233419998463778639024289893351195344198862028806005171507229377931477651194451840493689527865668174868093278784180977664 - (4809611781016236325832941158811915986286028664517092150322818857690191728079001498375221528534701412790545791067266174129365072440724772887 : Int) * 555750915529301660205919053157618880128033253951230981506327744158595941538887437736414903514496869427370974801841937542277435279920835) * (1626933786145727468665878544039492242055699997439631065040483155585325573664770048010008619178715629885796085324086400822815879776113624780155464640301629440 : Int) = (-143920331245104583158549803797027061988180635106974310836198973546638055473520389003862600485413376850982007051765888959793255103046524313091712293203710673 : Int) * 555750915529301660205919053157618880128033253951230981506327744158595941538887437736414903514496869427370974801841937542277435279920835 * 976160271687436481199527126423695345233419998463778639024289893351195344198862028806005171507229377931477651194451840493689527865668174868093278784180977664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082P00LogY) * q11EdgeS004G027082P00LogP6) / ((1 : Rat) - (q11EdgeS004G027082P00LogY ^ 2))))) = N3.frac (-143920331245104583158549803797027061988180635106974310836198973546638055473520389003862600485413376850982007051765888959793255103046524313091712293203710673) (1626933786145727468665878544039492242055699997439631065040483155585325573664770048010008619178715629885796085324086400822815879776113624780155464640301629440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G027082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1626933786145727468665878544039492242055699997439631065040483155585325573664770048010008619178715629885796085324086400822815879776113624780155464640301629440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (155156496634075877062404493717145179944581985229457003120468440588505322805859570313454496305343211163119896442803039629251087167369234540954157318144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-143920331245104583158549803797027061988180635106974310836198973546638055473520389003862600485413376850982007051765888959793255103046524313091712293203710673 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1626933786145727468665878544039492242055699997439631065040483155585325573664770048010008619178715629885796085324086400822815879776113624780155464640301629440) * (155156496634075877062404493717145179944581985229457003120468440588505322805859570313454496305343211163119896442803039629251087167369234540954157318144000000000000000000000 : Int) = (201367264023223059589263505634238788366514298084878984979623474664796683352710554068579383293501317564131759427757849063291696854797830469866569603669457189296355763433471 : Int) * 1626933786145727468665878544039492242055699997439631065040483155585325573664770048010008619178715629885796085324086400822815879776113624780155464640301629440 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082P00LogY) * q11EdgeS004G027082P00LogP6) / ((1 : Rat) - (q11EdgeS004G027082P00LogY ^ 2))))) + ((q11EdgeS004G027082P00LogK : Rat) * L2.lo)) = N3.frac (201367264023223059589263505634238788366514298084878984979623474664796683352710554068579383293501317564131759427757849063291696854797830469866569603669457189296355763433471) (155156496634075877062404493717145179944581985229457003120468440588505322805859570313454496305343211163119896442803039629251087167369234540954157318144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (555750915529301660205919053157618880128033253951230981506327744158595941538887437736414903514496869427370974801841937542277435279920835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (976160271687436481199527126423695345233419998463778639024289893351195344198862028806005171507229377931477651194451840493689527865668174868093278784180977664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4880801358437182405997635632118476726167099992318893195121449466755976720994310144030025857536146889657388255972259202468447639328340874340466393920904888320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-49162330104553453075633750940306680692304426631412954272398359704498748068901923396095098156387681721133869878086480693026761305498552 : Int) * 976160271687436481199527126423695345233419998463778639024289893351195344198862028806005171507229377931477651194451840493689527865668174868093278784180977664 + (4809611781016236325832941158811915986286028664517092150322818857690191728079001498375221528534701412790545791067266174129365072440724772887 : Int) * 555750915529301660205919053157618880128033253951230981506327744158595941538887437736414903514496869427370974801841937542277435279920835) * (4880801358437182405997635632118476726167099992318893195121449466755976720994310144030025857536146889657388255972259202468447639328340874340466393920904888320 : Int) = (-431760993735313701379531601228717927635130317201763069648310275468992663192372590109670520666225146800730735808283538973921854636477831645624412472363403149 : Int) * 555750915529301660205919053157618880128033253951230981506327744158595941538887437736414903514496869427370974801841937542277435279920835 * 976160271687436481199527126423695345233419998463778639024289893351195344198862028806005171507229377931477651194451840493689527865668174868093278784180977664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082P00LogY) * q11EdgeS004G027082P00LogP6) / ((1 : Rat) - (q11EdgeS004G027082P00LogY ^ 2))))) = N3.frac (-431760993735313701379531601228717927635130317201763069648310275468992663192372590109670520666225146800730735808283538973921854636477831645624412472363403149) (4880801358437182405997635632118476726167099992318893195121449466755976720994310144030025857536146889657388255972259202468447639328340874340466393920904888320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4880801358437182405997635632118476726167099992318893195121449466755976720994310144030025857536146889657388255972259202468447639328340874340466393920904888320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1006425575442 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4880801358437182405997635632118476726167099992318893195121449466755976720994310144030025857536146889657388255972259202468447639328340874340466393920904888320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-431760993735313701379531601228717927635130317201763069648310275468992663192372590109670520666225146800730735808283538973921854636477831645624412472363403149 : Int) * 1006425575442 + (1 : Int) * 4880801358437182405997635632118476726167099992318893195121449466755976720994310144030025857536146889657388255972259202468447639328340874340466393920904888320) * (4880801358437182405997635632118476726167099992318893195121449466755976720994310144030025857536146889657388255972259202468447639328340874340466393920904888320 : Int) = (-431760993730464061746423468331594520480468204443145577090045386896016595173134749639955524943450516646812240283539532707948925209571711108459172412845410189 : Int) * 4880801358437182405997635632118476726167099992318893195121449466755976720994310144030025857536146889657388255972259202468447639328340874340466393920904888320 * 1006425575442 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082P00LogY) * q11EdgeS004G027082P00LogP6) / ((1 : Rat) - (q11EdgeS004G027082P00LogY ^ 2))))) + ((q11EdgeS004G027082P00LogUp - q11EdgeS004G027082P00LogDown) / q11EdgeS004G027082P00LogDown)) = N3.frac (-431760993730464061746423468331594520480468204443145577090045386896016595173134749639955524943450516646812240283539532707948925209571711108459172412845410189) (4880801358437182405997635632118476726167099992318893195121449466755976720994310144030025857536146889657388255972259202468447639328340874340466393920904888320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G027082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4880801358437182405997635632118476726167099992318893195121449466755976720994310144030025857536146889657388255972259202468447639328340874340466393920904888320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (465469489902227631187213481151435539833745955688371009361405321765515968417578710940363488916029633489359689328409118887753261502107703622862471954432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-431760993730464061746423468331594520480468204443145577090045386896016595173134749639955524943450516646812240283539532707948925209571711108459172412845410189 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 4880801358437182405997635632118476726167099992318893195121449466755976720994310144030025857536146889657388255972259202468447639328340874340466393920904888320) * (465469489902227631187213481151435539833745955688371009361405321765515968417578710940363488916029633489359689328409118887753261502107703622862471954432000000000000000000000 : Int) = (604101792070131681031716788892191713600373446560050612019605223735041691678545377215918072933747421376991705493779073537106537461090762779128751984361795981444301511553027 : Int) * 4880801358437182405997635632118476726167099992318893195121449466755976720994310144030025857536146889657388255972259202468447639328340874340466393920904888320 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082P00LogY) * q11EdgeS004G027082P00LogP6) / ((1 : Rat) - (q11EdgeS004G027082P00LogY ^ 2))))) + ((q11EdgeS004G027082P00LogUp - q11EdgeS004G027082P00LogDown) / q11EdgeS004G027082P00LogDown)) + ((q11EdgeS004G027082P00LogK : Rat) * L2.hi)) = N3.frac (604101792070131681031716788892191713600373446560050612019605223735041691678545377215918072933747421376991705493779073537106537461090762779128751984361795981444301511553027) (465469489902227631187213481151435539833745955688371009361405321765515968417578710940363488916029633489359689328409118887753261502107703622862471954432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (155156496634075877062404493717145179944581985229457003120468440588505322805859570313454496305343211163119896442803039629251087167369234540954157318144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1426982775778 : Int) * 155156496634075877062404493717145179944581985229457003120468440588505322805859570313454496305343211163119896442803039629251087167369234540954157318144000000000000000000000 ≤ (201367264023223059589263505634238788366514298084878984979623474664796683352710554068579383293501317564131759427757849063291696854797830469866569603669457189296355763433471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90039922550318081381447408411210483859021622373197741639291859591405396558914583018352718822384311981877200455918088107116524226403831961790693741549889517534877891690496 rfl
  have hInt115 : (201367264023223059589263505634238788366514298084878984979623474664796683352710554068579383293501317564131759427757849063291696854797830469866569603669457189296355763433471 : Int) * 1099511627776 < ((1426982775778 : Int)+1) * 155156496634075877062404493717145179944581985229457003120468440588505322805859570313454496305343211163119896442803039629251087167369234540954157318144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65116574083757795680957085305934696085560362856259261481176580997099926246944987295101777482958899181242695986884951522134562940965402579163463576594110482465122108309503 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082P00LogY) * q11EdgeS004G027082P00LogP6) / ((1 : Rat) - (q11EdgeS004G027082P00LogY ^ 2))))) + ((q11EdgeS004G027082P00LogK : Rat) * L2.lo))) = N3.frac (1426982775778) 1099511627776 := root129_rdn_cert (1426982775778 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (465469489902227631187213481151435539833745955688371009361405321765515968417578710940363488916029633489359689328409118887753261502107703622862471954432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1426982775780 : Int)-1) * 465469489902227631187213481151435539833745955688371009361405321765515968417578710940363488916029633489359689328409118887753261502107703622862471954432000000000000000000000 < (604101792070131681031716788892191713600373446560050612019605223735041691678545377215918072933747421376991705493779073537106537461090762779128751984361795981444301511553027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313176894808387092956483114455277765021798505291010128569739374036374322657456645020848837392222522313102193927448713836916872985582858304113834762111446447005986510077951 rfl
  have hInt119 : (604101792070131681031716788892191713600373446560050612019605223735041691678545377215918072933747421376991705493779073537106537461090762779128751984361795981444301511553027 : Int) * 1099511627776 ≤ (1426982775780 : Int) * 465469489902227631187213481151435539833745955688371009361405321765515968417578710940363488916029633489359689328409118887753261502107703622862471954432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152292595093840538230730366696157774811947450397360880791665947729141645760122065919514651523807111176257495400960405050836388516524845318748637192320553552994013489922048 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082P00LogY) * q11EdgeS004G027082P00LogP6) / ((1 : Rat) - (q11EdgeS004G027082P00LogY ^ 2))))) + ((q11EdgeS004G027082P00LogUp - q11EdgeS004G027082P00LogDown) / q11EdgeS004G027082P00LogDown)) + ((q11EdgeS004G027082P00LogK : Rat) * L2.hi))) = N3.frac (1426982775780) 1099511627776 := root129_rup_cert (1426982775780 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G027082P00LogPositive.lo = N3.frac (713491387889) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G027082P00LogPositive.hi = N3.frac (356745693945) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1426982775778 : Int) * 549755813888 = (713491387889 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082P00LogY) * q11EdgeS004G027082P00LogP6) / ((1 : Rat) - (q11EdgeS004G027082P00LogY ^ 2))))) + ((q11EdgeS004G027082P00LogK : Rat) * L2.lo))) = q11EdgeS004G027082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1426982775780 : Int) * 274877906944 = (356745693945 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G027082P00LogY * q11EdgeS004G027082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082P00LogY) * q11EdgeS004G027082P00LogP6) / ((1 : Rat) - (q11EdgeS004G027082P00LogY ^ 2))))) + ((q11EdgeS004G027082P00LogUp - q11EdgeS004G027082P00LogDown) / q11EdgeS004G027082P00LogDown)) + ((q11EdgeS004G027082P00LogK : Rat) * L2.hi))) = q11EdgeS004G027082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G027082P00LogValue : QI := ⟨((713491387889 : Rat) / 549755813888), ((356745693945 : Rat) / 274877906944)⟩
theorem q11EdgeS004G027082P00LogValue_exact : logI q11EdgeS004G027082P00LogArgument = q11EdgeS004G027082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G027082P00LogArgument q11EdgeS004G027082P00LogK q11EdgeS004G027082P00LogPositive q11EdgeS004G027082P00LogValue q11EdgeS004G027082P00LogK_exact q11EdgeS004G027082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P00LogArgument = N3.frac (135496229499917083940321986706425288509025201) (37007127871676469940066328070505530025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37007127871676469940066328070505530025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37007127871676469940066328070505530024999999 rfl
  have hInt7 : (0 : Int) * 37007127871676469940066328070505530025000000 < (135496229499917083940321986706425288509025201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135496229499917083940321986706425288509025200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G027082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082P00LogPositive.lo = N3.frac (713491387889) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G027082P00LogPositive.hi = N3.frac (356745693945) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G027082P00LogValue.lo = N3.frac (713491387889) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G027082P00LogValue.hi = N3.frac (356745693945) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (713491387889 : Int) * 549755813888 = (713491387889 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G027082P00LogPositive.lo = q11EdgeS004G027082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (356745693945 : Int) * 274877906944 = (356745693945 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G027082P00LogPositive.hi = q11EdgeS004G027082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G027082P00AtanMagnitude : Rat := ((10348443966507893601351 : Rat) / 5329722035150000000000)
def q11EdgeS004G027082P00AtanReduced : Rat := ((5329722035150000000000 : Rat) / 10348443966507893601351)
def q11EdgeS004G027082P00AtanRatio : Rat := ((311000103792106398649 : Rat) / 26026609968165787202702)
def q11EdgeS004G027082P00AtanDown : Rat := ((6569204187 : Rat) / 549755813888)
def q11EdgeS004G027082P00AtanUp : Rat := ((13138408375 : Rat) / 1099511627776)
def q11EdgeS004G027082P00AtanIndex : Nat := 2
theorem q11EdgeS004G027082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G027082P00AtanArgument = q11EdgeS004G027082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G027082P00AtanArgument = N3.frac (10348443966507893601351) (5329722035150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt5 : (0 : Int) * 5329722035150000000000 ≤ (10348443966507893601351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10348443966507893601351 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G027082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G027082P00AtanMagnitude = N3.frac (10348443966507893601351) (5329722035150000000000) := rfl
  have hInt8 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10348443966507893601351 : Int) * 5329722035150000000000 = (10348443966507893601351 : Int) * 5329722035150000000000 := rfl
  have hBridge11 : q11EdgeS004G027082P00AtanArgument = q11EdgeS004G027082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G027082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G027082P00AtanMagnitude = q11EdgeS004G027082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G027082P00AtanMagnitude = N3.frac (10348443966507893601351) (5329722035150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt5 : (1 : Int) * 5329722035150000000000 < (10348443966507893601351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5018721931357893601350 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G027082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10348443966507893601351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10348443966507893601351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5329722035150000000000 * (10348443966507893601351 : Int) = (5329722035150000000000 : Int) * 1 * (10348443966507893601351 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G027082P00AtanMagnitude) = N3.frac (5329722035150000000000) (10348443966507893601351) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G027082P00AtanReduced = N3.frac (5329722035150000000000) (10348443966507893601351) := rfl
  have hInt14 : (10348443966507893601351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10348443966507893601351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5329722035150000000000 : Int) * 10348443966507893601351 = (5329722035150000000000 : Int) * 10348443966507893601351 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G027082P00AtanMagnitude) = q11EdgeS004G027082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G027082P00AtanIndex_exact : atIdx q11EdgeS004G027082P00AtanReduced = q11EdgeS004G027082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G027082P00AtanReduced = N3.frac (5329722035150000000000) (10348443966507893601351) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (10348443966507893601351 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10348443966507893601350 rfl
  have hInt12 : (1 : Int) * 10348443966507893601351 ≤ (5329722035150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32289332314692106398649 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G027082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (10348443966507893601351 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10348443966507893601350 rfl
  have hInt24 : (3 : Int) * 10348443966507893601351 ≤ (5329722035150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11592444381676319195947 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G027082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (10348443966507893601351 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10348443966507893601350 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (5329722035150000000000 : Int) * 8 < (5 : Int) * 10348443966507893601351 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9104443551339468006754 rfl
  have hBridge37 : q11EdgeS004G027082P00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G027082P00AtanIndex]
theorem q11EdgeS004G027082P00AtanRatio_exact : (q11EdgeS004G027082P00AtanReduced - (q11EdgeS004G027082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G027082P00AtanReduced * ((q11EdgeS004G027082P00AtanIndex : Rat) / 4)) = q11EdgeS004G027082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G027082P00AtanReduced = N3.frac (5329722035150000000000) (10348443966507893601351) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G027082P00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G027082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G027082P00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G027082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10348443966507893601351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20696887933015787202702 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5329722035150000000000 : Int) * 2 - (1 : Int) * 10348443966507893601351) * (20696887933015787202702 : Int) = (311000103792106398649 : Int) * 10348443966507893601351 * 2 := rfl
  have hBridge16 : (q11EdgeS004G027082P00AtanReduced - ((q11EdgeS004G027082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (311000103792106398649) (20696887933015787202702) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10348443966507893601351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10348443966507893601351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5329722035150000000000 : Int) * (1 : Int) * (10348443966507893601351 : Int) = (2664861017575000000000 : Int) * 10348443966507893601351 * 2 := rfl
  have hBridge22 : (q11EdgeS004G027082P00AtanReduced * ((q11EdgeS004G027082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (2664861017575000000000) (10348443966507893601351) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10348443966507893601351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10348443966507893601351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 10348443966507893601351 + (2664861017575000000000 : Int) * 1) * (10348443966507893601351 : Int) = (13013304984082893601351 : Int) * 1 * 10348443966507893601351 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G027082P00AtanReduced * ((q11EdgeS004G027082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (13013304984082893601351) (10348443966507893601351) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (20696887933015787202702 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10348443966507893601351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26026609968165787202702 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13013304984082893601351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (311000103792106398649 : Int) * 10348443966507893601351 * (26026609968165787202702 : Int) = (311000103792106398649 : Int) * 20696887933015787202702 * (13013304984082893601351 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G027082P00AtanReduced - ((q11EdgeS004G027082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G027082P00AtanReduced * ((q11EdgeS004G027082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (311000103792106398649) (26026609968165787202702) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G027082P00AtanRatio = N3.frac (311000103792106398649) (26026609968165787202702) := rfl
  have hInt35 : (26026609968165787202702 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (26026609968165787202702 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (311000103792106398649 : Int) * 26026609968165787202702 = (311000103792106398649 : Int) * 26026609968165787202702 := rfl
  have hBridge38 : ((q11EdgeS004G027082P00AtanReduced - ((q11EdgeS004G027082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G027082P00AtanReduced * ((q11EdgeS004G027082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G027082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G027082P00AtanDown_exact : rdn q11EdgeS004G027082P00AtanRatio = q11EdgeS004G027082P00AtanDown := by
  have hBridge1 : q11EdgeS004G027082P00AtanRatio = N3.frac (311000103792106398649) (26026609968165787202702) := rfl
  have hInt2 : 0 < (26026609968165787202702 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (13138408374 : Int) * 26026609968165787202702 ≤ (311000103792106398649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6382604674065165048076 rfl
  have hInt4 : (311000103792106398649 : Int) * 1099511627776 < ((13138408374 : Int)+1) * 26026609968165787202702 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19644005294100622154625 rfl
  have hBridge5 : (rdn q11EdgeS004G027082P00AtanRatio) = N3.frac (13138408374) 1099511627776 := root129_rdn_cert (13138408374 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G027082P00AtanDown = N3.frac (6569204187) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13138408374 : Int) * 549755813888 = (6569204187 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G027082P00AtanRatio) = q11EdgeS004G027082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G027082P00AtanUp_exact : rup q11EdgeS004G027082P00AtanRatio = q11EdgeS004G027082P00AtanUp := by
  have hBridge1 : q11EdgeS004G027082P00AtanRatio = N3.frac (311000103792106398649) (26026609968165787202702) := rfl
  have hInt2 : 0 < (26026609968165787202702 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((13138408375 : Int)-1) * 26026609968165787202702 < (311000103792106398649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6382604674065165048075 rfl
  have hInt4 : (311000103792106398649 : Int) * 1099511627776 ≤ (13138408375 : Int) * 26026609968165787202702 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19644005294100622154626 rfl
  have hBridge5 : (rup q11EdgeS004G027082P00AtanRatio) = N3.frac (13138408375) 1099511627776 := root129_rup_cert (13138408375 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G027082P00AtanUp = N3.frac (13138408375) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13138408375 : Int) * 1099511627776 = (13138408375 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G027082P00AtanRatio) = q11EdgeS004G027082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G027082P00AtanH0 : Rat := ((138688461135553257953774360574374302671753480934565728118331849190416784391588915697051303650608667422013768321791400419 : Rat) / (55 * 2 ^ 390))
def q11EdgeS004G027082P00AtanH1 : Rat := ((458864153742785052106858231779768066304695692742538306008638862452715891219694724392246699600687 : Rat) / (165 * 2 ^ 312))
def q11EdgeS004G027082P00AtanH2 : Rat := ((303645870680569410100641432367102121757727295920776569444632591031572499 : Rat) / (55 * 2 ^ 234))
def q11EdgeS004G027082P00AtanH3 : Rat := ((1004670801753100726367310559409151007537183307415 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G027082P00AtanH4 : Rat := ((3324157613947375745463263 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G027082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G027082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G027082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G027082P00AtanP1 : Rat := ((43154443650498330969 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G027082P00AtanP2 : Rat := ((1862306006784035713941769127454664478961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G027082P00AtanP3 : Rat := ((80366779629746231693822804283111194805837852501020515243209 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G027082P00AtanP4 : Rat := ((3468183662903900874599221161384581932305402448834642336450741462522877611639521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G027082P00AtanP5 : Rat := ((149667536450365288983482676219577474344479688664792224482530603681454030741131795892368378178625849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G027082P00AtanP6 : Rat := ((6458819268056193853820822286532055090443384712614976993442661571381835518988273777528696637155152988706621924420617681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G027082P00AtanH6_exact : hsum (-q11EdgeS004G027082P00AtanDown ^ 2) 6 0 = q11EdgeS004G027082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G027082P00AtanDown = N3.frac (6569204187) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6569204187 : Int) * (6569204187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (43154443650498330969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanDown) = N3.frac (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P00AtanDown ^ 2) = (q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanDown) := pow_two q11EdgeS004G027082P00AtanDown
  have hBridge8 : (q11EdgeS004G027082P00AtanDown ^ 2) = N3.frac (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P00AtanDown ^ 2)) = N3.frac (-43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G027082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G027082P00AtanH5_exact : hsum (-q11EdgeS004G027082P00AtanDown ^ 2) 5 1 = q11EdgeS004G027082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G027082P00AtanDown = N3.frac (6569204187) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6569204187 : Int) * (6569204187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (43154443650498330969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanDown) = N3.frac (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P00AtanDown ^ 2) = (q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanDown) := pow_two q11EdgeS004G027082P00AtanDown
  have hBridge8 : (q11EdgeS004G027082P00AtanDown ^ 2) = N3.frac (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P00AtanDown ^ 2)) = N3.frac (-43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-43154443650498330969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P00AtanDown ^ 2)) * q11EdgeS004G027082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G027082P00AtanDown ^ 2)) * q11EdgeS004G027082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G027082P00AtanDown ^ 2)) * q11EdgeS004G027082P00AtanH6)) = q11EdgeS004G027082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P00AtanDown ^ 2) 5 0 q11EdgeS004G027082P00AtanH6 q11EdgeS004G027082P00AtanH5 q11EdgeS004G027082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_921bf44363c2b417 : q11EdgeS004G027082P00AtanH4 = N3.frac (3324157613947375745463263) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G027082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P00AtanH4_exact : hsum (-q11EdgeS004G027082P00AtanDown ^ 2) 4 2 = q11EdgeS004G027082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G027082P00AtanDown = N3.frac (6569204187) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6569204187 : Int) * (6569204187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (43154443650498330969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanDown) = N3.frac (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P00AtanDown ^ 2) = (q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanDown) := pow_two q11EdgeS004G027082P00AtanDown
  have hBridge8 : (q11EdgeS004G027082P00AtanDown ^ 2) = N3.frac (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P00AtanDown ^ 2)) = N3.frac (-43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P00AtanH4 = N3.frac (3324157613947375745463263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_921bf44363c2b417
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-43154443650498330969 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-43154443650498330969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P00AtanDown ^ 2)) * q11EdgeS004G027082P00AtanH5) = N3.frac (-43154443650498330969) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-43154443650498330969 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324157613947375745463263 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G027082P00AtanDown ^ 2)) * q11EdgeS004G027082P00AtanH5)) = N3.frac (3324157613947375745463263) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324157613947375745463263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324157613947375745463263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G027082P00AtanDown ^ 2)) * q11EdgeS004G027082P00AtanH5)) = q11EdgeS004G027082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P00AtanDown ^ 2) 4 1 q11EdgeS004G027082P00AtanH5 q11EdgeS004G027082P00AtanH4 q11EdgeS004G027082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_19f7c4fdd93ba388 : q11EdgeS004G027082P00AtanH3 = N3.frac (1004670801753100726367310559409151007537183307415) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G027082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P00AtanH3_exact : hsum (-q11EdgeS004G027082P00AtanDown ^ 2) 3 3 = q11EdgeS004G027082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G027082P00AtanDown = N3.frac (6569204187) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6569204187 : Int) * (6569204187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (43154443650498330969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanDown) = N3.frac (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P00AtanDown ^ 2) = (q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanDown) := pow_two q11EdgeS004G027082P00AtanDown
  have hBridge8 : (q11EdgeS004G027082P00AtanDown ^ 2) = N3.frac (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P00AtanDown ^ 2)) = N3.frac (-43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P00AtanH3 = N3.frac (1004670801753100726367310559409151007537183307415) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_19f7c4fdd93ba388
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P00AtanH4 = N3.frac (3324157613947375745463263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_921bf44363c2b417
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-43154443650498330969 : Int) * (3324157613947375745463263 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-15939130270718556817537583327652639467187983 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P00AtanDown ^ 2)) * q11EdgeS004G027082P00AtanH4) = N3.frac (-15939130270718556817537583327652639467187983) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-15939130270718556817537583327652639467187983 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004670801753100726367310559409151007537183307415 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G027082P00AtanDown ^ 2)) * q11EdgeS004G027082P00AtanH4)) = N3.frac (1004670801753100726367310559409151007537183307415) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004670801753100726367310559409151007537183307415 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004670801753100726367310559409151007537183307415 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G027082P00AtanDown ^ 2)) * q11EdgeS004G027082P00AtanH4)) = q11EdgeS004G027082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P00AtanDown ^ 2) 3 2 q11EdgeS004G027082P00AtanH4 q11EdgeS004G027082P00AtanH3 q11EdgeS004G027082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_94ab0a54fc5e6be9 : q11EdgeS004G027082P00AtanH2 = N3.frac (303645870680569410100641432367102121757727295920776569444632591031572499) (((55 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G027082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P00AtanH2_exact : hsum (-q11EdgeS004G027082P00AtanDown ^ 2) 2 4 = q11EdgeS004G027082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G027082P00AtanDown = N3.frac (6569204187) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6569204187 : Int) * (6569204187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (43154443650498330969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanDown) = N3.frac (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P00AtanDown ^ 2) = (q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanDown) := pow_two q11EdgeS004G027082P00AtanDown
  have hBridge8 : (q11EdgeS004G027082P00AtanDown ^ 2) = N3.frac (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P00AtanDown ^ 2)) = N3.frac (-43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P00AtanH2 = N3.frac (303645870680569410100641432367102121757727295920776569444632591031572499) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_94ab0a54fc5e6be9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P00AtanH3 = N3.frac (1004670801753100726367310559409151007537183307415) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_19f7c4fdd93ba388
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-43154443650498330969 : Int) * (1004670801753100726367310559409151007537183307415 : Int) * (((11 * 2 ^ 234 : Nat) : Int) : Int) = (-6193715643079309297565114617399630024299770944087796503694963119305 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P00AtanDown ^ 2)) * q11EdgeS004G027082P00AtanH3) = N3.frac (-6193715643079309297565114617399630024299770944087796503694963119305) (((11 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 234 : Nat) : Int) + (-6193715643079309297565114617399630024299770944087796503694963119305 : Int) * 5) * (((55 * 2 ^ 234 : Nat) : Int) : Int) = (303645870680569410100641432367102121757727295920776569444632591031572499 : Int) * 5 * ((11 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G027082P00AtanDown ^ 2)) * q11EdgeS004G027082P00AtanH3)) = N3.frac (303645870680569410100641432367102121757727295920776569444632591031572499) (((55 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (303645870680569410100641432367102121757727295920776569444632591031572499 : Int) * ((55 * 2 ^ 234 : Nat) : Int) = (303645870680569410100641432367102121757727295920776569444632591031572499 : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G027082P00AtanDown ^ 2)) * q11EdgeS004G027082P00AtanH3)) = q11EdgeS004G027082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P00AtanDown ^ 2) 2 3 q11EdgeS004G027082P00AtanH3 q11EdgeS004G027082P00AtanH2 q11EdgeS004G027082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_12d1755fd21ed041 : q11EdgeS004G027082P00AtanH1 = N3.frac (458864153742785052106858231779768066304695692742538306008638862452715891219694724392246699600687) (((165 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G027082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P00AtanH1_exact : hsum (-q11EdgeS004G027082P00AtanDown ^ 2) 1 5 = q11EdgeS004G027082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G027082P00AtanDown = N3.frac (6569204187) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6569204187 : Int) * (6569204187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (43154443650498330969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanDown) = N3.frac (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P00AtanDown ^ 2) = (q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanDown) := pow_two q11EdgeS004G027082P00AtanDown
  have hBridge8 : (q11EdgeS004G027082P00AtanDown ^ 2) = N3.frac (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P00AtanDown ^ 2)) = N3.frac (-43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P00AtanH1 = N3.frac (458864153742785052106858231779768066304695692742538306008638862452715891219694724392246699600687) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_12d1755fd21ed041
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P00AtanH2 = N3.frac (303645870680569410100641432367102121757727295920776569444632591031572499) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_94ab0a54fc5e6be9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-43154443650498330969 : Int) * (303645870680569410100641432367102121757727295920776569444632591031572499 : Int) * (((55 * 2 ^ 312 : Nat) : Int) : Int) = (-13103668615991135899070968365548605659702327507937511556952659279709330329922925583020421531 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P00AtanDown ^ 2)) * q11EdgeS004G027082P00AtanH2) = N3.frac (-13103668615991135899070968365548605659702327507937511556952659279709330329922925583020421531) (((55 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 312 : Nat) : Int) + (-13103668615991135899070968365548605659702327507937511556952659279709330329922925583020421531 : Int) * 3) * (((165 * 2 ^ 312 : Nat) : Int) : Int) = (458864153742785052106858231779768066304695692742538306008638862452715891219694724392246699600687 : Int) * 3 * ((55 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G027082P00AtanDown ^ 2)) * q11EdgeS004G027082P00AtanH2)) = N3.frac (458864153742785052106858231779768066304695692742538306008638862452715891219694724392246699600687) (((165 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (458864153742785052106858231779768066304695692742538306008638862452715891219694724392246699600687 : Int) * ((165 * 2 ^ 312 : Nat) : Int) = (458864153742785052106858231779768066304695692742538306008638862452715891219694724392246699600687 : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G027082P00AtanDown ^ 2)) * q11EdgeS004G027082P00AtanH2)) = q11EdgeS004G027082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P00AtanDown ^ 2) 1 4 q11EdgeS004G027082P00AtanH2 q11EdgeS004G027082P00AtanH1 q11EdgeS004G027082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e851f77f146c8d38 : q11EdgeS004G027082P00AtanH0 = N3.frac (138688461135553257953774360574374302671753480934565728118331849190416784391588915697051303650608667422013768321791400419) (((55 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G027082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P00AtanH0_exact : hsum (-q11EdgeS004G027082P00AtanDown ^ 2) 0 6 = q11EdgeS004G027082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G027082P00AtanDown = N3.frac (6569204187) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6569204187 : Int) * (6569204187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (43154443650498330969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanDown) = N3.frac (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P00AtanDown ^ 2) = (q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanDown) := pow_two q11EdgeS004G027082P00AtanDown
  have hBridge8 : (q11EdgeS004G027082P00AtanDown ^ 2) = N3.frac (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P00AtanDown ^ 2)) = N3.frac (-43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P00AtanH0 = N3.frac (138688461135553257953774360574374302671753480934565728118331849190416784391588915697051303650608667422013768321791400419) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e851f77f146c8d38
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P00AtanH1 = N3.frac (458864153742785052106858231779768066304695692742538306008638862452715891219694724392246699600687) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_12d1755fd21ed041
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-43154443650498330969 : Int) * (458864153742785052106858231779768066304695692742538306008638862452715891219694724392246699600687 : Int) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (-6600675755308873447860578131217922127201297472644152846143592528156244081265655126913566586235633625562204088591901 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P00AtanDown ^ 2)) * q11EdgeS004G027082P00AtanH1) = N3.frac (-6600675755308873447860578131217922127201297472644152846143592528156244081265655126913566586235633625562204088591901) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 390 : Nat) : Int) + (-6600675755308873447860578131217922127201297472644152846143592528156244081265655126913566586235633625562204088591901 : Int) * 1) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (138688461135553257953774360574374302671753480934565728118331849190416784391588915697051303650608667422013768321791400419 : Int) * 1 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G027082P00AtanDown ^ 2)) * q11EdgeS004G027082P00AtanH1)) = N3.frac (138688461135553257953774360574374302671753480934565728118331849190416784391588915697051303650608667422013768321791400419) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (138688461135553257953774360574374302671753480934565728118331849190416784391588915697051303650608667422013768321791400419 : Int) * ((55 * 2 ^ 390 : Nat) : Int) = (138688461135553257953774360574374302671753480934565728118331849190416784391588915697051303650608667422013768321791400419 : Int) * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G027082P00AtanDown ^ 2)) * q11EdgeS004G027082P00AtanH1)) = q11EdgeS004G027082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P00AtanDown ^ 2) 0 5 q11EdgeS004G027082P00AtanH1 q11EdgeS004G027082P00AtanH0 q11EdgeS004G027082P00AtanH1_exact hBridge33
theorem q11EdgeS004G027082P00AtanP0_exact : (q11EdgeS004G027082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G027082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G027082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G027082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_657d7c176f78594f : q11EdgeS004G027082P00AtanP1 = N3.frac (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G027082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P00AtanP1_exact : (q11EdgeS004G027082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G027082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G027082P00AtanP1 = N3.frac (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_657d7c176f78594f
  have hBridge2 : q11EdgeS004G027082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G027082P00AtanDown = N3.frac (6569204187) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6569204187 : Int) * (6569204187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (43154443650498330969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanDown) = N3.frac (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P00AtanDown ^ 2) = (q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanDown) := pow_two q11EdgeS004G027082P00AtanDown
  have hBridge10 : (q11EdgeS004G027082P00AtanDown ^ 2) = N3.frac (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (43154443650498330969 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (43154443650498330969 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P00AtanP0 * (q11EdgeS004G027082P00AtanDown ^ 2)) = N3.frac (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43154443650498330969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (43154443650498330969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P00AtanP0 * (q11EdgeS004G027082P00AtanDown ^ 2)) = q11EdgeS004G027082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P00AtanDown ^ 2) 0 q11EdgeS004G027082P00AtanP0 q11EdgeS004G027082P00AtanP1 q11EdgeS004G027082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d342a5b6cee33c64 : q11EdgeS004G027082P00AtanP2 = N3.frac (1862306006784035713941769127454664478961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G027082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P00AtanP2_exact : (q11EdgeS004G027082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G027082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G027082P00AtanP2 = N3.frac (1862306006784035713941769127454664478961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d342a5b6cee33c64
  have hBridge2 : q11EdgeS004G027082P00AtanP1 = N3.frac (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_657d7c176f78594f
  have hBridge3 : q11EdgeS004G027082P00AtanDown = N3.frac (6569204187) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6569204187 : Int) * (6569204187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (43154443650498330969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanDown) = N3.frac (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P00AtanDown ^ 2) = (q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanDown) := pow_two q11EdgeS004G027082P00AtanDown
  have hBridge10 : (q11EdgeS004G027082P00AtanDown ^ 2) = N3.frac (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43154443650498330969 : Int) * (43154443650498330969 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1862306006784035713941769127454664478961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P00AtanP1 * (q11EdgeS004G027082P00AtanDown ^ 2)) = N3.frac (1862306006784035713941769127454664478961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1862306006784035713941769127454664478961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1862306006784035713941769127454664478961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P00AtanP1 * (q11EdgeS004G027082P00AtanDown ^ 2)) = q11EdgeS004G027082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P00AtanDown ^ 2) 1 q11EdgeS004G027082P00AtanP1 q11EdgeS004G027082P00AtanP2 q11EdgeS004G027082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b8dbd371e821c764 : q11EdgeS004G027082P00AtanP3 = N3.frac (80366779629746231693822804283111194805837852501020515243209) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G027082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P00AtanP3_exact : (q11EdgeS004G027082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G027082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G027082P00AtanP3 = N3.frac (80366779629746231693822804283111194805837852501020515243209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b8dbd371e821c764
  have hBridge2 : q11EdgeS004G027082P00AtanP2 = N3.frac (1862306006784035713941769127454664478961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d342a5b6cee33c64
  have hBridge3 : q11EdgeS004G027082P00AtanDown = N3.frac (6569204187) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6569204187 : Int) * (6569204187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (43154443650498330969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanDown) = N3.frac (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P00AtanDown ^ 2) = (q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanDown) := pow_two q11EdgeS004G027082P00AtanDown
  have hBridge10 : (q11EdgeS004G027082P00AtanDown ^ 2) = N3.frac (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1862306006784035713941769127454664478961 : Int) * (43154443650498330969 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (80366779629746231693822804283111194805837852501020515243209 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P00AtanP2 * (q11EdgeS004G027082P00AtanDown ^ 2)) = N3.frac (80366779629746231693822804283111194805837852501020515243209) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80366779629746231693822804283111194805837852501020515243209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (80366779629746231693822804283111194805837852501020515243209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P00AtanP2 * (q11EdgeS004G027082P00AtanDown ^ 2)) = q11EdgeS004G027082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P00AtanDown ^ 2) 2 q11EdgeS004G027082P00AtanP2 q11EdgeS004G027082P00AtanP3 q11EdgeS004G027082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5cf314de3f7d0ae1 : q11EdgeS004G027082P00AtanP4 = N3.frac (3468183662903900874599221161384581932305402448834642336450741462522877611639521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G027082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P00AtanP4_exact : (q11EdgeS004G027082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G027082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G027082P00AtanP4 = N3.frac (3468183662903900874599221161384581932305402448834642336450741462522877611639521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5cf314de3f7d0ae1
  have hBridge2 : q11EdgeS004G027082P00AtanP3 = N3.frac (80366779629746231693822804283111194805837852501020515243209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b8dbd371e821c764
  have hBridge3 : q11EdgeS004G027082P00AtanDown = N3.frac (6569204187) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6569204187 : Int) * (6569204187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (43154443650498330969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanDown) = N3.frac (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P00AtanDown ^ 2) = (q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanDown) := pow_two q11EdgeS004G027082P00AtanDown
  have hBridge10 : (q11EdgeS004G027082P00AtanDown ^ 2) = N3.frac (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (80366779629746231693822804283111194805837852501020515243209 : Int) * (43154443650498330969 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3468183662903900874599221161384581932305402448834642336450741462522877611639521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P00AtanP3 * (q11EdgeS004G027082P00AtanDown ^ 2)) = N3.frac (3468183662903900874599221161384581932305402448834642336450741462522877611639521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3468183662903900874599221161384581932305402448834642336450741462522877611639521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3468183662903900874599221161384581932305402448834642336450741462522877611639521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P00AtanP3 * (q11EdgeS004G027082P00AtanDown ^ 2)) = q11EdgeS004G027082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P00AtanDown ^ 2) 3 q11EdgeS004G027082P00AtanP3 q11EdgeS004G027082P00AtanP4 q11EdgeS004G027082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_553e4a07155e870c : q11EdgeS004G027082P00AtanP5 = N3.frac (149667536450365288983482676219577474344479688664792224482530603681454030741131795892368378178625849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G027082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P00AtanP5_exact : (q11EdgeS004G027082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G027082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G027082P00AtanP5 = N3.frac (149667536450365288983482676219577474344479688664792224482530603681454030741131795892368378178625849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_553e4a07155e870c
  have hBridge2 : q11EdgeS004G027082P00AtanP4 = N3.frac (3468183662903900874599221161384581932305402448834642336450741462522877611639521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5cf314de3f7d0ae1
  have hBridge3 : q11EdgeS004G027082P00AtanDown = N3.frac (6569204187) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6569204187 : Int) * (6569204187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (43154443650498330969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanDown) = N3.frac (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P00AtanDown ^ 2) = (q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanDown) := pow_two q11EdgeS004G027082P00AtanDown
  have hBridge10 : (q11EdgeS004G027082P00AtanDown ^ 2) = N3.frac (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3468183662903900874599221161384581932305402448834642336450741462522877611639521 : Int) * (43154443650498330969 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (149667536450365288983482676219577474344479688664792224482530603681454030741131795892368378178625849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P00AtanP4 * (q11EdgeS004G027082P00AtanDown ^ 2)) = N3.frac (149667536450365288983482676219577474344479688664792224482530603681454030741131795892368378178625849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (149667536450365288983482676219577474344479688664792224482530603681454030741131795892368378178625849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (149667536450365288983482676219577474344479688664792224482530603681454030741131795892368378178625849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P00AtanP4 * (q11EdgeS004G027082P00AtanDown ^ 2)) = q11EdgeS004G027082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P00AtanDown ^ 2) 4 q11EdgeS004G027082P00AtanP4 q11EdgeS004G027082P00AtanP5 q11EdgeS004G027082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a7afaf91204b490c : q11EdgeS004G027082P00AtanP6 = N3.frac (6458819268056193853820822286532055090443384712614976993442661571381835518988273777528696637155152988706621924420617681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G027082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P00AtanP6_exact : (q11EdgeS004G027082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G027082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G027082P00AtanP6 = N3.frac (6458819268056193853820822286532055090443384712614976993442661571381835518988273777528696637155152988706621924420617681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a7afaf91204b490c
  have hBridge2 : q11EdgeS004G027082P00AtanP5 = N3.frac (149667536450365288983482676219577474344479688664792224482530603681454030741131795892368378178625849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_553e4a07155e870c
  have hBridge3 : q11EdgeS004G027082P00AtanDown = N3.frac (6569204187) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6569204187 : Int) * (6569204187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (43154443650498330969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanDown) = N3.frac (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P00AtanDown ^ 2) = (q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanDown) := pow_two q11EdgeS004G027082P00AtanDown
  have hBridge10 : (q11EdgeS004G027082P00AtanDown ^ 2) = N3.frac (43154443650498330969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (149667536450365288983482676219577474344479688664792224482530603681454030741131795892368378178625849 : Int) * (43154443650498330969 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (6458819268056193853820822286532055090443384712614976993442661571381835518988273777528696637155152988706621924420617681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P00AtanP5 * (q11EdgeS004G027082P00AtanDown ^ 2)) = N3.frac (6458819268056193853820822286532055090443384712614976993442661571381835518988273777528696637155152988706621924420617681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6458819268056193853820822286532055090443384712614976993442661571381835518988273777528696637155152988706621924420617681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (6458819268056193853820822286532055090443384712614976993442661571381835518988273777528696637155152988706621924420617681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P00AtanP5 * (q11EdgeS004G027082P00AtanDown ^ 2)) = q11EdgeS004G027082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P00AtanDown ^ 2) 5 q11EdgeS004G027082P00AtanP5 q11EdgeS004G027082P00AtanP6 q11EdgeS004G027082P00AtanP5_exact hBridge19
def q11EdgeS004G027082P00AtanSeries : QI := ⟨((275354863784920226218199074897633891183517778455919850867327874344250713094974394811707484607459975775348811137492863370677761334741673312994060703421487 : Rat) / (55 * 2 ^ 507)), ((275354863805879231377791666913587371309247148848991985147789751351031924196334230078569583289353933272352887482621041703988443845313119896260079011441617 : Rat) / (55 * 2 ^ 507))⟩
def q11EdgeS004G027082P00AtanShifted : QI := ⟨((1045223327032964697330808510143108981149891735992047000460804688377180235651990544252910274346517885835159734218201387208434260768277683942518103551881989360331296728831 : Rat) / (5245208740234375 * 2 ^ 507)), ((209044665406992700764963834862017607671220989140600303418425644039322391796293994442055803660208249148145043038767813139617243937690827878194227929959969557229670158797 : Rat) / (1049041748046875 * 2 ^ 507))⟩
def q11EdgeS004G027082P00AtanPositive : QI := ⟨((481386601359729797195253722392249888683942296340333671831491554629518502270662590039799866236027136739712339070161625581688905885947591670676339143387593214141575015987 : Rat) / (1049041748046875 * 2 ^ 507)), ((2406933006800647792481267831025340793280387913661494821185016370429204933133816610654249383655304618586950653809229298136579079147461765114426708689246919260803070564609 : Rat) / (5245208740234375 * 2 ^ 507))⟩
def q11EdgeS004G027082P00AtanValue : QI := ⟨((602092552895 : Rat) / 549755813888), ((9407696139 : Rat) / 8589934592)⟩
private theorem root158SharedFracBridge_22420e696f64c91d : q11EdgeS004G027082P00AtanSeries.lo = N3.frac (275354863784920226218199074897633891183517778455919850867327874344250713094974394811707484607459975775348811137492863370677761334741673312994060703421487) (((55 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G027082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd40b397189b8eb3 : q11EdgeS004G027082P00AtanSeries.hi = N3.frac (275354863805879231377791666913587371309247148848991985147789751351031924196334230078569583289353933272352887482621041703988443845313119896260079011441617) (((55 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G027082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P00AtanSeries_exact : atser q11EdgeS004G027082P00AtanRatio = q11EdgeS004G027082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G027082P00AtanRatio q11EdgeS004G027082P00AtanDown q11EdgeS004G027082P00AtanUp q11EdgeS004G027082P00AtanH0 q11EdgeS004G027082P00AtanP6 q11EdgeS004G027082P00AtanSeries
    q11EdgeS004G027082P00AtanDown_exact q11EdgeS004G027082P00AtanUp_exact q11EdgeS004G027082P00AtanH0_exact q11EdgeS004G027082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P00AtanDown = N3.frac (6569204187) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G027082P00AtanUp = N3.frac (13138408375) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G027082P00AtanH0 = N3.frac (138688461135553257953774360574374302671753480934565728118331849190416784391588915697051303650608667422013768321791400419) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e851f77f146c8d38
  have hBridge7 : q11EdgeS004G027082P00AtanP6 = N3.frac (6458819268056193853820822286532055090443384712614976993442661571381835518988273777528696637155152988706621924420617681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a7afaf91204b490c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (6569204187 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6569204187 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G027082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (6569204187 : Int) * (138688461135553257953774360574374302671753480934565728118331849190416784391588915697051303650608667422013768321791400419 : Int) * (((55 * 2 ^ 429 : Nat) : Int) : Int) = (911072819580263236711425581938427394016488253587173854181649215157138500300302152579859447495386843127183342831160030973088354353 : Int) * 549755813888 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanH0) = N3.frac (911072819580263236711425581938427394016488253587173854181649215157138500300302152579859447495386843127183342831160030973088354353) (((55 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6569204187 : Int) * (6458819268056193853820822286532055090443384712614976993442661571381835518988273777528696637155152988706621924420617681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (42429302578791024015803411712469290009855346540562098584232203939145553267083086103243820461452450782037104460529919219151430347 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanP6) = N3.frac (42429302578791024015803411712469290009855346540562098584232203939145553267083086103243820461452450782037104460529919219151430347) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (42429302578791024015803411712469290009855346540562098584232203939145553267083086103243820461452450782037104460529919219151430347 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3263792506060848001215647054805330000758103580043238352633246456857350251314083546403370804727111598618238804656147632242417719 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanP6) / (13 : Rat)) = N3.frac (3263792506060848001215647054805330000758103580043238352633246456857350251314083546403370804727111598618238804656147632242417719) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((55 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : ((911072819580263236711425581938427394016488253587173854181649215157138500300302152579859447495386843127183342831160030973088354353 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (3263792506060848001215647054805330000758103580043238352633246456857350251314083546403370804727111598618238804656147632242417719 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((55 * 2 ^ 507 : Nat) : Int) : Int) = (275354863784920226218199074897633891183517778455919850867327874344250713094974394811707484607459975775348811137492863370677761334741673312994060703421487 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanH0) - ((q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanP6) / (13 : Rat))) = N3.frac (275354863784920226218199074897633891183517778455919850867327874344250713094974394811707484607459975775348811137492863370677761334741673312994060703421487) (((55 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((55 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt37 : ((911072819580263236711425581938427394016488253587173854181649215157138500300302152579859447495386843127183342831160030973088354353 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (3263792506060848001215647054805330000758103580043238352633246456857350251314083546403370804727111598618238804656147632242417719 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((55 * 2 ^ 507 : Nat) : Int) : Int) = (275354863784920226218199433914809557876797912177095879453627957735644517851193184468817738915987620324538915508281383352953609341010185489233607369370577 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanH0) + ((q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanP6) / (13 : Rat))) = N3.frac (275354863784920226218199433914809557876797912177095879453627957735644517851193184468817738915987620324538915508281383352953609341010185489233607369370577) (((55 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13138408375 : Int) * 549755813888 - (6569204187 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G027082P00AtanUp - q11EdgeS004G027082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((55 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((55 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt47 : ((275354863784920226218199433914809557876797912177095879453627957735644517851193184468817738915987620324538915508281383352953609341010185489233607369370577 : Int) * 1099511627776 + (1 : Int) * ((55 * 2 ^ 507 : Nat) : Int)) * (((55 * 2 ^ 507 : Nat) : Int) : Int) = (275354863805879231377791666913587371309247148848991985147789751351031924196334230078569583289353933272352887482621041703988443845313119896260079011441617 : Int) * ((55 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanH0) + ((q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G027082P00AtanUp - q11EdgeS004G027082P00AtanDown)) = N3.frac (275354863805879231377791666913587371309247148848991985147789751351031924196334230078569583289353933272352887482621041703988443845313119896260079011441617) (((55 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G027082P00AtanSeries.lo = N3.frac (275354863784920226218199074897633891183517778455919850867327874344250713094974394811707484607459975775348811137492863370677761334741673312994060703421487) (((55 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_22420e696f64c91d
  have hBridge52 : q11EdgeS004G027082P00AtanSeries.hi = N3.frac (275354863805879231377791666913587371309247148848991985147789751351031924196334230078569583289353933272352887482621041703988443845313119896260079011441617) (((55 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd40b397189b8eb3
  have hInt53 : (((55 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt54 : (((55 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt55 : (275354863784920226218199074897633891183517778455919850867327874344250713094974394811707484607459975775348811137492863370677761334741673312994060703421487 : Int) * ((55 * 2 ^ 507 : Nat) : Int) = (275354863784920226218199074897633891183517778455919850867327874344250713094974394811707484607459975775348811137492863370677761334741673312994060703421487 : Int) * ((55 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanH0) - ((q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanP6) / (13 : Rat))) = q11EdgeS004G027082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((55 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt58 : (((55 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt59 : (275354863805879231377791666913587371309247148848991985147789751351031924196334230078569583289353933272352887482621041703988443845313119896260079011441617 : Int) * ((55 * 2 ^ 507 : Nat) : Int) = (275354863805879231377791666913587371309247148848991985147789751351031924196334230078569583289353933272352887482621041703988443845313119896260079011441617 : Int) * ((55 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanH0) + ((q11EdgeS004G027082P00AtanDown * q11EdgeS004G027082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G027082P00AtanUp - q11EdgeS004G027082P00AtanDown)) = q11EdgeS004G027082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_00c2d513a6cdbe6d : q11EdgeS004G027082P00AtanShifted.lo = N3.frac (1045223327032964697330808510143108981149891735992047000460804688377180235651990544252910274346517885835159734218201387208434260768277683942518103551881989360331296728831) (((5245208740234375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G027082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5597552a26266f28 : q11EdgeS004G027082P00AtanShifted.hi = N3.frac (209044665406992700764963834862017607671220989140600303418425644039322391796293994442055803660208249148145043038767813139617243937690827878194227929959969557229670158797) (((1049041748046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G027082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P00AtanShifted_exact : atanS q11EdgeS004G027082P00AtanReduced = q11EdgeS004G027082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G027082P00AtanReduced q11EdgeS004G027082P00AtanRatio q11EdgeS004G027082P00AtanIndex q11EdgeS004G027082P00AtanSeries q11EdgeS004G027082P00AtanShifted
    q11EdgeS004G027082P00AtanIndex_exact q11EdgeS004G027082P00AtanRatio_exact q11EdgeS004G027082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G027082P00AtanSeries.lo = N3.frac (275354863784920226218199074897633891183517778455919850867327874344250713094974394811707484607459975775348811137492863370677761334741673312994060703421487) (((55 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_22420e696f64c91d
  have hBridge9 : q11EdgeS004G027082P00AtanSeries.hi = N3.frac (275354863805879231377791666913587371309247148848991985147789751351031924196334230078569583289353933272352887482621041703988443845313119896260079011441617) (((55 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd40b397189b8eb3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((55 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt12 : (((5245208740234375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt13 : ((463647609000806116214 : Int) * ((55 * 2 ^ 507 : Nat) : Int) + (275354863784920226218199074897633891183517778455919850867327874344250713094974394811707484607459975775348811137492863370677761334741673312994060703421487 : Int) * 1000000000000000000000) * (((5245208740234375 * 2 ^ 507 : Nat) : Int) : Int) = (1045223327032964697330808510143108981149891735992047000460804688377180235651990544252910274346517885835159734218201387208434260768277683942518103551881989360331296728831 : Int) * 1000000000000000000000 * ((55 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G027082P00AtanSeries.lo) = N3.frac (1045223327032964697330808510143108981149891735992047000460804688377180235651990544252910274346517885835159734218201387208434260768277683942518103551881989360331296728831) (((5245208740234375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((55 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt17 : (((1049041748046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt18 : ((463647609000806116215 : Int) * ((55 * 2 ^ 507 : Nat) : Int) + (275354863805879231377791666913587371309247148848991985147789751351031924196334230078569583289353933272352887482621041703988443845313119896260079011441617 : Int) * 1000000000000000000000) * (((1049041748046875 * 2 ^ 507 : Nat) : Int) : Int) = (209044665406992700764963834862017607671220989140600303418425644039322391796293994442055803660208249148145043038767813139617243937690827878194227929959969557229670158797 : Int) * 1000000000000000000000 * ((55 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G027082P00AtanSeries.hi) = N3.frac (209044665406992700764963834862017607671220989140600303418425644039322391796293994442055803660208249148145043038767813139617243937690827878194227929959969557229670158797) (((1049041748046875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G027082P00AtanShifted.lo = N3.frac (1045223327032964697330808510143108981149891735992047000460804688377180235651990544252910274346517885835159734218201387208434260768277683942518103551881989360331296728831) (((5245208740234375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_00c2d513a6cdbe6d
  have hBridge21 : q11EdgeS004G027082P00AtanShifted.hi = N3.frac (209044665406992700764963834862017607671220989140600303418425644039322391796293994442055803660208249148145043038767813139617243937690827878194227929959969557229670158797) (((1049041748046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5597552a26266f28
  have hInt22 : (((5245208740234375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt23 : (((5245208740234375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt24 : (1045223327032964697330808510143108981149891735992047000460804688377180235651990544252910274346517885835159734218201387208434260768277683942518103551881989360331296728831 : Int) * ((5245208740234375 * 2 ^ 507 : Nat) : Int) = (1045223327032964697330808510143108981149891735992047000460804688377180235651990544252910274346517885835159734218201387208434260768277683942518103551881989360331296728831 : Int) * ((5245208740234375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G027082P00AtanSeries.lo) = q11EdgeS004G027082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((1049041748046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt27 : (((1049041748046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt28 : (209044665406992700764963834862017607671220989140600303418425644039322391796293994442055803660208249148145043038767813139617243937690827878194227929959969557229670158797 : Int) * ((1049041748046875 * 2 ^ 507 : Nat) : Int) = (209044665406992700764963834862017607671220989140600303418425644039322391796293994442055803660208249148145043038767813139617243937690827878194227929959969557229670158797 : Int) * ((1049041748046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G027082P00AtanSeries.hi) = q11EdgeS004G027082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G027082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f047b884c8a1d60d : q11EdgeS004G027082P00AtanPositive.lo = N3.frac (481386601359729797195253722392249888683942296340333671831491554629518502270662590039799866236027136739712339070161625581688905885947591670676339143387593214141575015987) (((1049041748046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G027082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b61547a4da49ccab : q11EdgeS004G027082P00AtanPositive.hi = N3.frac (2406933006800647792481267831025340793280387913661494821185016370429204933133816610654249383655304618586950653809229298136579079147461765114426708689246919260803070564609) (((5245208740234375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G027082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P00AtanPositive_exact : atanP q11EdgeS004G027082P00AtanMagnitude = q11EdgeS004G027082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G027082P00AtanMagnitude q11EdgeS004G027082P00AtanReduced q11EdgeS004G027082P00AtanShifted q11EdgeS004G027082P00AtanPositive
    q11EdgeS004G027082P00AtanReduced_exact q11EdgeS004G027082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P00AtanMagnitude = N3.frac (10348443966507893601351) (5329722035150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt7 : (1 : Int) * 5329722035150000000000 < (10348443966507893601351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5018721931357893601350 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G027082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G027082P00AtanShifted.lo = N3.frac (1045223327032964697330808510143108981149891735992047000460804688377180235651990544252910274346517885835159734218201387208434260768277683942518103551881989360331296728831) (((5245208740234375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_00c2d513a6cdbe6d
  have hBridge24 : q11EdgeS004G027082P00AtanShifted.hi = N3.frac (209044665406992700764963834862017607671220989140600303418425644039322391796293994442055803660208249148145043038767813139617243937690827878194227929959969557229670158797) (((1049041748046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5597552a26266f28
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1049041748046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt32 : (((1049041748046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt33 : ((157079632679489661923 : Int) * ((1049041748046875 * 2 ^ 507 : Nat) : Int) - (209044665406992700764963834862017607671220989140600303418425644039322391796293994442055803660208249148145043038767813139617243937690827878194227929959969557229670158797 : Int) * 100000000000000000000) * (((1049041748046875 * 2 ^ 507 : Nat) : Int) : Int) = (481386601359729797195253722392249888683942296340333671831491554629518502270662590039799866236027136739712339070161625581688905885947591670676339143387593214141575015987 : Int) * 100000000000000000000 * ((1049041748046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G027082P00AtanShifted.hi) = N3.frac (481386601359729797195253722392249888683942296340333671831491554629518502270662590039799866236027136739712339070161625581688905885947591670676339143387593214141575015987) (((1049041748046875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5245208740234375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt42 : (((5245208740234375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt43 : ((314159265358979323847 : Int) * ((5245208740234375 * 2 ^ 507 : Nat) : Int) - (1045223327032964697330808510143108981149891735992047000460804688377180235651990544252910274346517885835159734218201387208434260768277683942518103551881989360331296728831 : Int) * 200000000000000000000) * (((5245208740234375 * 2 ^ 507 : Nat) : Int) : Int) = (2406933006800647792481267831025340793280387913661494821185016370429204933133816610654249383655304618586950653809229298136579079147461765114426708689246919260803070564609 : Int) * 200000000000000000000 * ((5245208740234375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G027082P00AtanShifted.lo) = N3.frac (2406933006800647792481267831025340793280387913661494821185016370429204933133816610654249383655304618586950653809229298136579079147461765114426708689246919260803070564609) (((5245208740234375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G027082P00AtanPositive.lo = N3.frac (481386601359729797195253722392249888683942296340333671831491554629518502270662590039799866236027136739712339070161625581688905885947591670676339143387593214141575015987) (((1049041748046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f047b884c8a1d60d
  have hBridge46 : q11EdgeS004G027082P00AtanPositive.hi = N3.frac (2406933006800647792481267831025340793280387913661494821185016370429204933133816610654249383655304618586950653809229298136579079147461765114426708689246919260803070564609) (((5245208740234375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b61547a4da49ccab
  have hInt47 : (((1049041748046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt48 : (((1049041748046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt49 : (481386601359729797195253722392249888683942296340333671831491554629518502270662590039799866236027136739712339070161625581688905885947591670676339143387593214141575015987 : Int) * ((1049041748046875 * 2 ^ 507 : Nat) : Int) = (481386601359729797195253722392249888683942296340333671831491554629518502270662590039799866236027136739712339070161625581688905885947591670676339143387593214141575015987 : Int) * ((1049041748046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G027082P00AtanShifted.hi) = q11EdgeS004G027082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((5245208740234375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt52 : (((5245208740234375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt53 : (2406933006800647792481267831025340793280387913661494821185016370429204933133816610654249383655304618586950653809229298136579079147461765114426708689246919260803070564609 : Int) * ((5245208740234375 * 2 ^ 507 : Nat) : Int) = (2406933006800647792481267831025340793280387913661494821185016370429204933133816610654249383655304618586950653809229298136579079147461765114426708689246919260803070564609 : Int) * ((5245208740234375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G027082P00AtanShifted.lo) = q11EdgeS004G027082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G027082P00AtanValue_exact : atanI q11EdgeS004G027082P00AtanArgument = q11EdgeS004G027082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G027082P00AtanArgument q11EdgeS004G027082P00AtanMagnitude q11EdgeS004G027082P00AtanPositive q11EdgeS004G027082P00AtanValue
    q11EdgeS004G027082P00AtanMagnitude_exact q11EdgeS004G027082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P00AtanArgument = N3.frac (10348443966507893601351) (5329722035150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt7 : (0 : Int) * 5329722035150000000000 ≤ (10348443966507893601351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10348443966507893601351 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G027082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082P00AtanPositive.lo = N3.frac (481386601359729797195253722392249888683942296340333671831491554629518502270662590039799866236027136739712339070161625581688905885947591670676339143387593214141575015987) (((1049041748046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f047b884c8a1d60d
  have hBridge10 : q11EdgeS004G027082P00AtanPositive.hi = N3.frac (2406933006800647792481267831025340793280387913661494821185016370429204933133816610654249383655304618586950653809229298136579079147461765114426708689246919260803070564609) (((5245208740234375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b61547a4da49ccab
  have hInt11 : 0 < ((1049041748046875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1049041748046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt12 : (1204185105790 : Int) * ((1049041748046875 * 2 ^ 507 : Nat) : Int) ≤ (481386601359729797195253722392249888683942296340333671831491554629518502270662590039799866236027136739712339070161625581688905885947591670676339143387593214141575015987 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 257376424714371631940084868699165790670058864718096636108338978836972113261848930388383221179663008312342699218410506143744299804767448423839240931734888344279593254912 rfl
  have hInt13 : (481386601359729797195253722392249888683942296340333671831491554629518502270662590039799866236027136739712339070161625581688905885947591670676339143387593214141575015987 : Int) * 1099511627776 < ((1204185105790 : Int)+1) * ((1049041748046875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 182165771170120074238444021255712025179343753769131301932630321078280227563974068924555878131676661226960932683483546359934775170876342147286415849065111655720406745087 rfl
  have hBridge14 : (rdn q11EdgeS004G027082P00AtanPositive.lo) = N3.frac (1204185105790) 1099511627776 := root129_rdn_cert (1204185105790 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((5245208740234375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 5245208740234375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt16 : ((1204185105792 : Int)-1) * ((5245208740234375 * 2 ^ 507 : Nat) : Int) < (2406933006800647792481267831025340793280387913661494821185016370429204933133816610654249383655304618586950653809229298136579079147461765114426708689246919260803070564609 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1286882138070348463575671249394894390691784333554350158665770940431654750458516057459634029062317290709099829097590300279630213569494769254021055974830789472232966979583 rfl
  have hInt17 : (2406933006800647792481267831025340793280387913661494821185016370429204933133816610654249383655304618586950653809229298136579079147461765114426708689246919260803070564609 : Int) * 1099511627776 ≤ (1204185105792 : Int) * ((5245208740234375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 910828841352110067316973200379494688555228758881789531539075559144606953670598939105061467494381056987418330411879962238765161308724183601607227929169210527767033020416 rfl
  have hBridge18 : (rup q11EdgeS004G027082P00AtanPositive.hi) = N3.frac (1204185105792) 1099511627776 := root129_rup_cert (1204185105792 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G027082P00AtanValue.lo = N3.frac (602092552895) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G027082P00AtanValue.hi = N3.frac (9407696139) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1204185105790 : Int) * 549755813888 = (602092552895 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G027082P00AtanPositive.lo) = q11EdgeS004G027082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1204185105792 : Int) * 8589934592 = (9407696139 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G027082P00AtanPositive.hi) = q11EdgeS004G027082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G027082P00 : EV := ⟨⟨((99585906773 : Rat) / 274877906944), ((398343627097 : Rat) / 1099511627776)⟩, ⟨((713491387889 : Rat) / 1099511627776), ((356745693945 : Rat) / 549755813888)⟩, ⟨((602092552895 : Rat) / 549755813888), ((9407696139 : Rat) / 8589934592)⟩⟩
theorem q11EdgeS004G027082P00AtU_exact : edge q11EdgeS004G027082P00U q11EdgeS004G027082Y = q11EdgeS004G027082P00 := by
  refine q11Edge082_exact q11EdgeS004G027082P00U q11EdgeS004G027082Y q11EdgeS004G027082P00LogArgument q11EdgeS004G027082P00AtanArgument q11EdgeS004G027082P00LogValue q11EdgeS004G027082P00AtanValue q11EdgeS004G027082P00
    q11EdgeS004G027082P00LogArgument_exact q11EdgeS004G027082P00AtanArgument_exact q11EdgeS004G027082P00LogValue_exact q11EdgeS004G027082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P00U = N3.frac (10348443966507893601351) (6083348409525503245000) := rfl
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
  have hInt18 : (0 : Int) * 6083348409525503245000 ≤ (10348443966507893601351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10348443966507893601351 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G027082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1216669681905100649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1216669681905100648 rfl
  have hInt22 : (0 : Int) * 1216669681905100649 ≤ (1065944407030000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1065944407030000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G027082P00LogValue.lo = N3.frac (713491387889) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G027082P00LogValue.hi = N3.frac (356745693945) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (713491387889 : Int) * (1099511627776 : Int) = (713491387889 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P00LogValue.lo) = N3.frac (713491387889) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (356745693945 : Int) * (549755813888 : Int) = (356745693945 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P00LogValue.hi) = N3.frac (356745693945) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G027082P00AtanValue.lo = N3.frac (602092552895) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G027082P00AtanValue.hi = N3.frac (9407696139) (8589934592) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((713491387889 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-386020239887 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P00LogValue.lo) - (1 : Rat)) = N3.frac (-386020239887) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6688712312085926736695520133120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10348443966507893601351 : Int) * (-386020239887 : Int) * (6688712312085926736695520133120000 : Int) = (-3994708822408554881672585367287337 : Int) * 6083348409525503245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P00LogValue.lo) - (1 : Rat))) = N3.frac (-3994708822408554881672585367287337) (6688712312085926736695520133120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5225556493817130263043375104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1065944407030000000 : Int) * (602092552895 : Int) * (5225556493817130263043375104 : Int) = (5014040541194060037905078125 : Int) * 1216669681905100649 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G027082Y * q11EdgeS004G027082P00AtanValue.lo) = N3.frac (5014040541194060037905078125) (5225556493817130263043375104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6688712312085926736695520133120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5225556493817130263043375104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6688712312085926736695520133120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3994708822408554881672585367287337 : Int) * 5225556493817130263043375104 + (5014040541194060037905078125 : Int) * 6688712312085926736695520133120000) * (6688712312085926736695520133120000 : Int) = (2423263070319841966845914632712663 : Int) * 6688712312085926736695520133120000 * 5225556493817130263043375104 := rfl
  have hBridge57 : ((q11EdgeS004G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P00AtanValue.lo)) = N3.frac (2423263070319841966845914632712663) (6688712312085926736695520133120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((356745693945 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-193010119943 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P00LogValue.hi) - (1 : Rat)) = N3.frac (-193010119943) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3344356156042963368347760066560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10348443966507893601351 : Int) * (-193010119943 : Int) * (3344356156042963368347760066560000 : Int) = (-1997354411199103218853038736842993 : Int) * 6083348409525503245000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1997354411199103218853038736842993) (3344356156042963368347760066560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (81649320215892660360052736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1065944407030000000 : Int) * (9407696139 : Int) * (81649320215892660360052736 : Int) = (78344383456287308259140625 : Int) * 1216669681905100649 * 8589934592 := rfl
  have hBridge72 : (q11EdgeS004G027082Y * q11EdgeS004G027082P00AtanValue.hi) = N3.frac (78344383456287308259140625) (81649320215892660360052736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3344356156042963368347760066560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (81649320215892660360052736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3344356156042963368347760066560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1997354411199103218853038736842993 : Int) * 81649320215892660360052736 + (78344383456287308259140625 : Int) * 3344356156042963368347760066560000) * (3344356156042963368347760066560000 : Int) = (1211631535170424927441361263157007 : Int) * 3344356156042963368347760066560000 * 81649320215892660360052736 := rfl
  have hBridge77 : ((q11EdgeS004G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P00AtanValue.hi)) = N3.frac (1211631535170424927441361263157007) (3344356156042963368347760066560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6688712312085926736695520133120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (398343627092 : Int) * 6688712312085926736695520133120000 ≤ (2423263070319841966845914632712663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5611469254356278134905795130687488 rfl
  have hInt80 : (2423263070319841966845914632712663 : Int) * 1099511627776 < ((398343627092 : Int)+1) * 6688712312085926736695520133120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1077243057729648601789725002432511 rfl
  have hBridge81 : (rdn ((q11EdgeS004G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P00AtanValue.lo))) = N3.frac (398343627092) 1099511627776 := root129_rdn_cert (398343627092 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3344356156042963368347760066560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((398343627097 : Int)-1) * 3344356156042963368347760066560000 < (1211631535170424927441361263157007 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 977518588749587642375483720466431 rfl
  have hInt84 : (1211631535170424927441361263157007 : Int) * 1099511627776 ≤ (398343627097 : Int) * 3344356156042963368347760066560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2366837567293375725972276346093568 rfl
  have hBridge85 : (rup ((q11EdgeS004G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P00AtanValue.hi))) = N3.frac (398343627097) 1099511627776 := root129_rup_cert (398343627097 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G027082P00.g.lo = N3.frac (99585906773) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (398343627092 : Int) * 274877906944 = (99585906773 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P00AtanValue.lo))) = q11EdgeS004G027082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G027082P00.g.hi = N3.frac (398343627097) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (398343627097 : Int) * 1099511627776 = (398343627097 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P00AtanValue.hi))) = q11EdgeS004G027082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G027082P00.l.lo = N3.frac (713491387889) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (713491387889 : Int) * 1099511627776 = (713491387889 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P00LogValue.lo) = q11EdgeS004G027082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G027082P00.l.hi = N3.frac (356745693945) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (356745693945 : Int) * 549755813888 = (356745693945 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P00LogValue.hi) = q11EdgeS004G027082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G027082P00.a.lo = N3.frac (602092552895) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (602092552895 : Int) * 549755813888 = (602092552895 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G027082P00AtanValue.lo = q11EdgeS004G027082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G027082P00.a.hi = N3.frac (9407696139) (8589934592) := rfl
  have hInt112 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (9407696139 : Int) * 8589934592 = (9407696139 : Int) * 8589934592 := rfl
  have hBridge115 : q11EdgeS004G027082P00AtanValue.hi = q11EdgeS004G027082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G027082P00_exact : edge (q11EdgeS004G027082X - pinnedEdge 0) q11EdgeS004G027082Y = q11EdgeS004G027082P00 := by
  rw [q11EdgeS004G027082P00U_exact]
  exact q11EdgeS004G027082P00AtU_exact

end Li2Lean.P0.Q11Data
end
