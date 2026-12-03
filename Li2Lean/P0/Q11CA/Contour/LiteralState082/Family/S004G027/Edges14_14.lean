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
def q11EdgeS004G027082E0U : Rat := ((11869281068889269412601 : Rat) / 6083348409525503245000)
def q11EdgeS004G027082E0LogArgument : Rat := ((169285770064256655666986359963923727577585201 : Rat) / 37007127871676469940066328070505530025000000)
def q11EdgeS004G027082E0AtanArgument : Rat := ((11869281068889269412601 : Rat) / 5329722035150000000000)
theorem q11EdgeS004G027082E0U_exact : q11EdgeS004G027082X = q11EdgeS004G027082E0U := by
  have hBridge1 : q11EdgeS004G027082X = N3.frac (11869281068889269412601) (6083348409525503245000) := rfl
  have hBridge2 : q11EdgeS004G027082E0U = N3.frac (11869281068889269412601) (6083348409525503245000) := rfl
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11869281068889269412601 : Int) * 6083348409525503245000 = (11869281068889269412601 : Int) * 6083348409525503245000 := rfl
  have hBridge6 : q11EdgeS004G027082X = q11EdgeS004G027082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G027082E0LogArgument_exact : q11EdgeS004G027082E0U ^ 2 + q11EdgeS004G027082Y ^ 2 = q11EdgeS004G027082E0LogArgument := by
  have hBridge1 : q11EdgeS004G027082E0U = N3.frac (11869281068889269412601) (6083348409525503245000) := rfl
  have hInt2 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11869281068889269412601 : Int) * (11869281068889269412601 : Int) * (37007127871676469940066328070505530025000000 : Int) = (140879833092293197831463859963923727577585201 : Int) * 6083348409525503245000 * 6083348409525503245000 := rfl
  have hBridge6 : (q11EdgeS004G027082E0U * q11EdgeS004G027082E0U) = N3.frac (140879833092293197831463859963923727577585201) (37007127871676469940066328070505530025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082E0U ^ 2) = (q11EdgeS004G027082E0U * q11EdgeS004G027082E0U) := pow_two q11EdgeS004G027082E0U
  have hBridge8 : (q11EdgeS004G027082E0U ^ 2) = N3.frac (140879833092293197831463859963923727577585201) (37007127871676469940066328070505530025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((140879833092293197831463859963923727577585201 : Int) * 1480285114867058797602653122820221201 + (1136237478878538313420900000000000000 : Int) * 37007127871676469940066328070505530025000000) * (37007127871676469940066328070505530025000000 : Int) = (169285770064256655666986359963923727577585201 : Int) * 37007127871676469940066328070505530025000000 * 1480285114867058797602653122820221201 := rfl
  have hBridge21 : ((q11EdgeS004G027082E0U ^ 2) + (q11EdgeS004G027082Y ^ 2)) = N3.frac (169285770064256655666986359963923727577585201) (37007127871676469940066328070505530025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G027082E0LogArgument = N3.frac (169285770064256655666986359963923727577585201) (37007127871676469940066328070505530025000000) := rfl
  have hInt23 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (169285770064256655666986359963923727577585201 : Int) * 37007127871676469940066328070505530025000000 = (169285770064256655666986359963923727577585201 : Int) * 37007127871676469940066328070505530025000000 := rfl
  have hBridge26 : ((q11EdgeS004G027082E0U ^ 2) + (q11EdgeS004G027082Y ^ 2)) = q11EdgeS004G027082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G027082E0AtanArgument_exact : q11EdgeS004G027082E0U / q11EdgeS004G027082Y = q11EdgeS004G027082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G027082E0U = N3.frac (11869281068889269412601) (6083348409525503245000) := rfl
  have hBridge2 : q11EdgeS004G027082Y = N3.frac (1065944407030000000) (1216669681905100649) := rfl
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1065944407030000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11869281068889269412601 : Int) * 1216669681905100649 * (5329722035150000000000 : Int) = (11869281068889269412601 : Int) * 6083348409525503245000 * (1065944407030000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G027082E0U / q11EdgeS004G027082Y) = N3.frac (11869281068889269412601) (5329722035150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G027082E0AtanArgument = N3.frac (11869281068889269412601) (5329722035150000000000) := rfl
  have hInt10 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11869281068889269412601 : Int) * 5329722035150000000000 = (11869281068889269412601 : Int) * 5329722035150000000000 := rfl
  have hBridge13 : (q11EdgeS004G027082E0U / q11EdgeS004G027082Y) = q11EdgeS004G027082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G027082E0LogK : Int := 2
def q11EdgeS004G027082E0LogDown : Rat := ((314351050911 : Rat) / 274877906944)
def q11EdgeS004G027082E0LogUp : Rat := ((1257404203645 : Rat) / 1099511627776)
def q11EdgeS004G027082E0LogY : Rat := ((39473143967 : Rat) / 589228957855)
theorem q11EdgeS004G027082E0LogK_exact : logRed q11EdgeS004G027082E0LogArgument = q11EdgeS004G027082E0LogK := by
  have hBridge1 : q11EdgeS004G027082E0LogArgument = N3.frac (169285770064256655666986359963923727577585201) (37007127871676469940066328070505530025000000) := rfl
  have hInt2 : (37007127871676469940066328070505530025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7558574942100244849874619319473654348454801 : Int) * 169285770064256655666986359963923727577585201 + (-34576019627860638308810059610071863818195491 : Int) * 37007127871676469940066328070505530025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G027082E0LogArgument.num = (169285770064256655666986359963923727577585201 : Int) ∧ q11EdgeS004G027082E0LogArgument.den = (37007127871676469940066328070505530025000000 : Nat) := N3.canonical hInt2 (7558574942100244849874619319473654348454801) (-34576019627860638308810059610071863818195491) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 169285770064256655666986359963923727577585201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (169285770064256655666986359963923727577585201 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 169285770064256655666986359963923727577585201 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (169285770064256655666986359963923727577585201 : Int) * 1 * (148028511486705879760265312282022120100000000 : Int) = (169285770064256655666986359963923727577585201 : Int) * 37007127871676469940066328070505530025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G027082E0LogArgument / pow2z (2 : Int)) = N3.frac (169285770064256655666986359963923727577585201) (148028511486705879760265312282022120100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (169285770064256655666986359963923727577585201 : Int) * 3 ≤ (4 : Int) * 148028511486705879760265312282022120100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84256735754053552040102169236317297667244397 rfl
  have hBridge42 : (q11EdgeS004G027082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (148028511486705879760265312282022120100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148028511486705879760265312282022120099999999 rfl
  have hInt45 : (2 : Int) * 148028511486705879760265312282022120100000000 ≤ (169285770064256655666986359963923727577585201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211800287219358207480428455327726942532755603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G027082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G027082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G027082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 169285770064256655666986359963923727577585201 : Int) - (Nat.log2 37007127871676469940066328070505530025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G027082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G027082E0LogDown_exact : rdn (q11EdgeS004G027082E0LogArgument / pow2z q11EdgeS004G027082E0LogK) = q11EdgeS004G027082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G027082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G027082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G027082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082E0LogArgument = N3.frac (169285770064256655666986359963923727577585201) (37007127871676469940066328070505530025000000) := rfl
  have hInt10 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (148028511486705879760265312282022120100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (169285770064256655666986359963923727577585201 : Int) * 1 * (148028511486705879760265312282022120100000000 : Int) = (169285770064256655666986359963923727577585201 : Int) * 37007127871676469940066328070505530025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082E0LogArgument / pow2z q11EdgeS004G027082E0LogK) = N3.frac (169285770064256655666986359963923727577585201) (148028511486705879760265312282022120100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (148028511486705879760265312282022120100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1257404203644 : Int) * 148028511486705879760265312282022120100000000 ≤ (169285770064256655666986359963923727577585201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116374355041285004189858082407260038438142976 rfl
  have hInt18 : (169285770064256655666986359963923727577585201 : Int) * 1099511627776 < ((1257404203644 : Int)+1) * 148028511486705879760265312282022120100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31654156445420875570407229874762081661857023 rfl
  have hBridge19 : (rdn (q11EdgeS004G027082E0LogArgument / pow2z q11EdgeS004G027082E0LogK)) = N3.frac (1257404203644) 1099511627776 := root129_rdn_cert (1257404203644 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G027082E0LogDown = N3.frac (314351050911) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1257404203644 : Int) * 274877906944 = (314351050911 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G027082E0LogArgument / pow2z q11EdgeS004G027082E0LogK)) = q11EdgeS004G027082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G027082E0LogUp_exact : rup (q11EdgeS004G027082E0LogArgument / pow2z q11EdgeS004G027082E0LogK) = q11EdgeS004G027082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G027082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G027082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G027082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082E0LogArgument = N3.frac (169285770064256655666986359963923727577585201) (37007127871676469940066328070505530025000000) := rfl
  have hInt10 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (148028511486705879760265312282022120100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (169285770064256655666986359963923727577585201 : Int) * 1 * (148028511486705879760265312282022120100000000 : Int) = (169285770064256655666986359963923727577585201 : Int) * 37007127871676469940066328070505530025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082E0LogArgument / pow2z q11EdgeS004G027082E0LogK) = N3.frac (169285770064256655666986359963923727577585201) (148028511486705879760265312282022120100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (148028511486705879760265312282022120100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1257404203645 : Int)-1) * 148028511486705879760265312282022120100000000 < (169285770064256655666986359963923727577585201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116374355041285004189858082407260038438142975 rfl
  have hInt18 : (169285770064256655666986359963923727577585201 : Int) * 1099511627776 ≤ (1257404203645 : Int) * 148028511486705879760265312282022120100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31654156445420875570407229874762081661857024 rfl
  have hBridge19 : (rup (q11EdgeS004G027082E0LogArgument / pow2z q11EdgeS004G027082E0LogK)) = N3.frac (1257404203645) 1099511627776 := root129_rup_cert (1257404203645 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G027082E0LogUp = N3.frac (1257404203645) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1257404203645 : Int) * 1099511627776 = (1257404203645 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G027082E0LogArgument / pow2z q11EdgeS004G027082E0LogK)) = q11EdgeS004G027082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G027082E0LogY_exact : logCoordinate q11EdgeS004G027082E0LogDown = q11EdgeS004G027082E0LogY := by
  have hBridge1 : q11EdgeS004G027082E0LogDown = N3.frac (314351050911) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((314351050911 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (39473143967 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G027082E0LogDown - (1 : Rat)) = N3.frac (39473143967) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((314351050911 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (589228957855 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G027082E0LogDown + (1 : Rat)) = N3.frac (589228957855) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39473143967 : Int) * 274877906944 * (589228957855 : Int) = (39473143967 : Int) * 274877906944 * (589228957855 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G027082E0LogDown - (1 : Rat)) / (q11EdgeS004G027082E0LogDown + (1 : Rat))) = N3.frac (39473143967) (589228957855) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G027082E0LogDown = ((q11EdgeS004G027082E0LogDown - (1 : Rat)) / (q11EdgeS004G027082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G027082E0LogDown = N3.frac (39473143967) (589228957855) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G027082E0LogY = N3.frac (39473143967) (589228957855) := rfl
  have hInt23 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39473143967 : Int) * 589228957855 = (39473143967 : Int) * 589228957855 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G027082E0LogDown = q11EdgeS004G027082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G027082E0LogH0 : Rat := ((3501265159634272828088867819907325836103752662957695628041418581909370420306404599084103672714273631757632905398299481212 : Rat) / 3496021195944351795182255584286900808104716967308251980313236732829391680284541058817391400183313025801959051438408203125)
def q11EdgeS004G027082E0LogH1 : Rat := ((3365551486049546889401090497444175002162877203891658288445409174774748379277544765859016381437383 : Rat) / 10069453311095681971990792830567106115097513252284742232619520867153270036296340628592979833203125)
def q11EdgeS004G027082E0LogH2 : Rat := ((5819189853296890803154102599600135680010175777938729878817458995814293472 : Rat) / 29002653102321104634525936271753881067430031937356368136974896242410203125)
def q11EdgeS004G027082E0LogH3 : Rat := ((11975408775090557792466687754194773717758748218223 : Rat) / 83535209011465983202712467390714974369012758083125)
def q11EdgeS004G027082E0LogH4 : Rat := ((3833121574375538604685076 : Rat) / 34371885712714047253901475)
def q11EdgeS004G027082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G027082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G027082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G027082E0LogP1 : Rat := ((1558129094639508497089 : Rat) / 347190764774889366201025)
def q11EdgeS004G027082E0LogP2 : Rat := ((2427766275562134426758141532581031521473921 : Rat) / 120541427144972558734072824517626225640711050625)
def q11EdgeS004G027082E0LogP3 : Rat := ((3782773268937960017238972039177339764135248667764696248817915969 : Rat) / 41850870277519631507252433292574142954444490530095769317424092701890625)
def q11EdgeS004G027082E0LogP4 : Rat := ((5894049088756837631915742302700788452155822880676163790607348358920243520152283114241 : Rat) / 14530235658146727232309946364454698578784290407337290378960347571649740312115931642991312890625)
def q11EdgeS004G027082E0LogP5 : Rat := ((9183689370425511480241656239803487403923215980585918066915925494064092497846803111214305286454294402944449 : Rat) / 5044763630511330151778146586272584138679245263071070678662679268152080346730939478812974603439124135356362267587890625)
def q11EdgeS004G027082E0LogP6 : Rat := ((14309373604191579984208574189137911867164199771780536240861990228848282467630663866411415762038389906006718696016155156345208961 : Rat) / 1751495342985776118332997157743562324015358057737288680960534563535656892908774411426508282703969967806637368442551854149703140525449462890625)
theorem q11EdgeS004G027082E0LogH6_exact : hsum (q11EdgeS004G027082E0LogY ^ 2) 6 0 = q11EdgeS004G027082E0LogH6 := by
  have hBridge1 : q11EdgeS004G027082E0LogY = N3.frac (39473143967) (589228957855) := rfl
  have hInt2 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39473143967 : Int) * (39473143967 : Int) * (347190764774889366201025 : Int) = (1558129094639508497089 : Int) * 589228957855 * 589228957855 := rfl
  have hBridge6 : (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogY) = N3.frac (1558129094639508497089) (347190764774889366201025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082E0LogY ^ 2) = (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogY) := pow_two q11EdgeS004G027082E0LogY
  have hBridge8 : (q11EdgeS004G027082E0LogY ^ 2) = N3.frac (1558129094639508497089) (347190764774889366201025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G027082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G027082E0LogH5_exact : hsum (q11EdgeS004G027082E0LogY ^ 2) 5 1 = q11EdgeS004G027082E0LogH5 := by
  have hBridge1 : q11EdgeS004G027082E0LogY = N3.frac (39473143967) (589228957855) := rfl
  have hInt2 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39473143967 : Int) * (39473143967 : Int) * (347190764774889366201025 : Int) = (1558129094639508497089 : Int) * 589228957855 * 589228957855 := rfl
  have hBridge6 : (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogY) = N3.frac (1558129094639508497089) (347190764774889366201025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082E0LogY ^ 2) = (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogY) := pow_two q11EdgeS004G027082E0LogY
  have hBridge8 : (q11EdgeS004G027082E0LogY ^ 2) = N3.frac (1558129094639508497089) (347190764774889366201025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1558129094639508497089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 347190764774889366201025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G027082E0LogY ^ 2) * q11EdgeS004G027082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G027082E0LogY ^ 2) * q11EdgeS004G027082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G027082E0LogY ^ 2) * q11EdgeS004G027082E0LogH6)) = q11EdgeS004G027082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082E0LogY ^ 2) 5 0 q11EdgeS004G027082E0LogH6 q11EdgeS004G027082E0LogH5 q11EdgeS004G027082E0LogH6_exact hBridge32
theorem q11EdgeS004G027082E0LogH4_exact : hsum (q11EdgeS004G027082E0LogY ^ 2) 4 2 = q11EdgeS004G027082E0LogH4 := by
  have hBridge1 : q11EdgeS004G027082E0LogY = N3.frac (39473143967) (589228957855) := rfl
  have hInt2 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39473143967 : Int) * (39473143967 : Int) * (347190764774889366201025 : Int) = (1558129094639508497089 : Int) * 589228957855 * 589228957855 := rfl
  have hBridge6 : (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogY) = N3.frac (1558129094639508497089) (347190764774889366201025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082E0LogY ^ 2) = (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogY) := pow_two q11EdgeS004G027082E0LogY
  have hBridge8 : (q11EdgeS004G027082E0LogY ^ 2) = N3.frac (1558129094639508497089) (347190764774889366201025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082E0LogH4 = N3.frac (3833121574375538604685076) (34371885712714047253901475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3819098412523783028211275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1558129094639508497089 : Int) * (1 : Int) * (3819098412523783028211275 : Int) = (1558129094639508497089 : Int) * 347190764774889366201025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G027082E0LogY ^ 2) * q11EdgeS004G027082E0LogH5) = N3.frac (1558129094639508497089) (3819098412523783028211275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3819098412523783028211275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34371885712714047253901475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3819098412523783028211275 + (1558129094639508497089 : Int) * 9) * (34371885712714047253901475 : Int) = (3833121574375538604685076 : Int) * 9 * 3819098412523783028211275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G027082E0LogY ^ 2) * q11EdgeS004G027082E0LogH5)) = N3.frac (3833121574375538604685076) (34371885712714047253901475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34371885712714047253901475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34371885712714047253901475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3833121574375538604685076 : Int) * 34371885712714047253901475 = (3833121574375538604685076 : Int) * 34371885712714047253901475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G027082E0LogY ^ 2) * q11EdgeS004G027082E0LogH5)) = q11EdgeS004G027082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082E0LogY ^ 2) 4 1 q11EdgeS004G027082E0LogH5 q11EdgeS004G027082E0LogH4 q11EdgeS004G027082E0LogH5_exact hBridge32
theorem q11EdgeS004G027082E0LogH3_exact : hsum (q11EdgeS004G027082E0LogY ^ 2) 3 3 = q11EdgeS004G027082E0LogH3 := by
  have hBridge1 : q11EdgeS004G027082E0LogY = N3.frac (39473143967) (589228957855) := rfl
  have hInt2 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39473143967 : Int) * (39473143967 : Int) * (347190764774889366201025 : Int) = (1558129094639508497089 : Int) * 589228957855 * 589228957855 := rfl
  have hBridge6 : (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogY) = N3.frac (1558129094639508497089) (347190764774889366201025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082E0LogY ^ 2) = (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogY) := pow_two q11EdgeS004G027082E0LogY
  have hBridge8 : (q11EdgeS004G027082E0LogY ^ 2) = N3.frac (1558129094639508497089) (347190764774889366201025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082E0LogH3 = N3.frac (11975408775090557792466687754194773717758748218223) (83535209011465983202712467390714974369012758083125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082E0LogH4 = N3.frac (3833121574375538604685076) (34371885712714047253901475) := rfl
  have hInt19 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34371885712714047253901475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11933601287352283314673209627244996338430394011875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1558129094639508497089 : Int) * (3833121574375538604685076 : Int) * (11933601287352283314673209627244996338430394011875 : Int) = (5972498248324925399068303849968197046907743764 : Int) * 347190764774889366201025 * 34371885712714047253901475 := rfl
  have hBridge23 : ((q11EdgeS004G027082E0LogY ^ 2) * q11EdgeS004G027082E0LogH4) = N3.frac (5972498248324925399068303849968197046907743764) (11933601287352283314673209627244996338430394011875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11933601287352283314673209627244996338430394011875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83535209011465983202712467390714974369012758083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11933601287352283314673209627244996338430394011875 + (5972498248324925399068303849968197046907743764 : Int) * 7) * (83535209011465983202712467390714974369012758083125 : Int) = (11975408775090557792466687754194773717758748218223 : Int) * 7 * 11933601287352283314673209627244996338430394011875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G027082E0LogY ^ 2) * q11EdgeS004G027082E0LogH4)) = N3.frac (11975408775090557792466687754194773717758748218223) (83535209011465983202712467390714974369012758083125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83535209011465983202712467390714974369012758083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83535209011465983202712467390714974369012758083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11975408775090557792466687754194773717758748218223 : Int) * 83535209011465983202712467390714974369012758083125 = (11975408775090557792466687754194773717758748218223 : Int) * 83535209011465983202712467390714974369012758083125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G027082E0LogY ^ 2) * q11EdgeS004G027082E0LogH4)) = q11EdgeS004G027082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082E0LogY ^ 2) 3 2 q11EdgeS004G027082E0LogH4 q11EdgeS004G027082E0LogH3 q11EdgeS004G027082E0LogH4_exact hBridge32
theorem q11EdgeS004G027082E0LogH2_exact : hsum (q11EdgeS004G027082E0LogY ^ 2) 2 4 = q11EdgeS004G027082E0LogH2 := by
  have hBridge1 : q11EdgeS004G027082E0LogY = N3.frac (39473143967) (589228957855) := rfl
  have hInt2 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39473143967 : Int) * (39473143967 : Int) * (347190764774889366201025 : Int) = (1558129094639508497089 : Int) * 589228957855 * 589228957855 := rfl
  have hBridge6 : (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogY) = N3.frac (1558129094639508497089) (347190764774889366201025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082E0LogY ^ 2) = (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogY) := pow_two q11EdgeS004G027082E0LogY
  have hBridge8 : (q11EdgeS004G027082E0LogY ^ 2) = N3.frac (1558129094639508497089) (347190764774889366201025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082E0LogH2 = N3.frac (5819189853296890803154102599600135680010175777938729878817458995814293472) (29002653102321104634525936271753881067430031937356368136974896242410203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082E0LogH3 = N3.frac (11975408775090557792466687754194773717758748218223) (83535209011465983202712467390714974369012758083125) := rfl
  have hInt19 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83535209011465983202712467390714974369012758083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29002653102321104634525936271753881067430031937356368136974896242410203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1558129094639508497089 : Int) * (11975408775090557792466687754194773717758748218223 : Int) * (29002653102321104634525936271753881067430031937356368136974896242410203125 : Int) = (18659232832669876248915345249359466524169390467456251422479747332252847 : Int) * 347190764774889366201025 * 83535209011465983202712467390714974369012758083125 := rfl
  have hBridge23 : ((q11EdgeS004G027082E0LogY ^ 2) * q11EdgeS004G027082E0LogH3) = N3.frac (18659232832669876248915345249359466524169390467456251422479747332252847) (29002653102321104634525936271753881067430031937356368136974896242410203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29002653102321104634525936271753881067430031937356368136974896242410203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29002653102321104634525936271753881067430031937356368136974896242410203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29002653102321104634525936271753881067430031937356368136974896242410203125 + (18659232832669876248915345249359466524169390467456251422479747332252847 : Int) * 5) * (29002653102321104634525936271753881067430031937356368136974896242410203125 : Int) = (5819189853296890803154102599600135680010175777938729878817458995814293472 : Int) * 5 * 29002653102321104634525936271753881067430031937356368136974896242410203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G027082E0LogY ^ 2) * q11EdgeS004G027082E0LogH3)) = N3.frac (5819189853296890803154102599600135680010175777938729878817458995814293472) (29002653102321104634525936271753881067430031937356368136974896242410203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29002653102321104634525936271753881067430031937356368136974896242410203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29002653102321104634525936271753881067430031937356368136974896242410203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5819189853296890803154102599600135680010175777938729878817458995814293472 : Int) * 29002653102321104634525936271753881067430031937356368136974896242410203125 = (5819189853296890803154102599600135680010175777938729878817458995814293472 : Int) * 29002653102321104634525936271753881067430031937356368136974896242410203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G027082E0LogY ^ 2) * q11EdgeS004G027082E0LogH3)) = q11EdgeS004G027082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082E0LogY ^ 2) 2 3 q11EdgeS004G027082E0LogH3 q11EdgeS004G027082E0LogH2 q11EdgeS004G027082E0LogH3_exact hBridge32
theorem q11EdgeS004G027082E0LogH1_exact : hsum (q11EdgeS004G027082E0LogY ^ 2) 1 5 = q11EdgeS004G027082E0LogH1 := by
  have hBridge1 : q11EdgeS004G027082E0LogY = N3.frac (39473143967) (589228957855) := rfl
  have hInt2 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39473143967 : Int) * (39473143967 : Int) * (347190764774889366201025 : Int) = (1558129094639508497089 : Int) * 589228957855 * 589228957855 := rfl
  have hBridge6 : (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogY) = N3.frac (1558129094639508497089) (347190764774889366201025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082E0LogY ^ 2) = (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogY) := pow_two q11EdgeS004G027082E0LogY
  have hBridge8 : (q11EdgeS004G027082E0LogY ^ 2) = N3.frac (1558129094639508497089) (347190764774889366201025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082E0LogH1 = N3.frac (3365551486049546889401090497444175002162877203891658288445409174774748379277544765859016381437383) (10069453311095681971990792830567106115097513252284742232619520867153270036296340628592979833203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082E0LogH2 = N3.frac (5819189853296890803154102599600135680010175777938729878817458995814293472) (29002653102321104634525936271753881067430031937356368136974896242410203125) := rfl
  have hInt19 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29002653102321104634525936271753881067430031937356368136974896242410203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10069453311095681971990792830567106115097513252284742232619520867153270036296340628592979833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1558129094639508497089 : Int) * (5819189853296890803154102599600135680010175777938729878817458995814293472 : Int) * (10069453311095681971990792830567106115097513252284742232619520867153270036296340628592979833203125 : Int) = (9067049017652898737492887255139630463706119796744210905568885723658367178764556328023103703008 : Int) * 347190764774889366201025 * 29002653102321104634525936271753881067430031937356368136974896242410203125 := rfl
  have hBridge23 : ((q11EdgeS004G027082E0LogY ^ 2) * q11EdgeS004G027082E0LogH2) = N3.frac (9067049017652898737492887255139630463706119796744210905568885723658367178764556328023103703008) (10069453311095681971990792830567106115097513252284742232619520867153270036296340628592979833203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10069453311095681971990792830567106115097513252284742232619520867153270036296340628592979833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10069453311095681971990792830567106115097513252284742232619520867153270036296340628592979833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10069453311095681971990792830567106115097513252284742232619520867153270036296340628592979833203125 + (9067049017652898737492887255139630463706119796744210905568885723658367178764556328023103703008 : Int) * 3) * (10069453311095681971990792830567106115097513252284742232619520867153270036296340628592979833203125 : Int) = (3365551486049546889401090497444175002162877203891658288445409174774748379277544765859016381437383 : Int) * 3 * 10069453311095681971990792830567106115097513252284742232619520867153270036296340628592979833203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G027082E0LogY ^ 2) * q11EdgeS004G027082E0LogH2)) = N3.frac (3365551486049546889401090497444175002162877203891658288445409174774748379277544765859016381437383) (10069453311095681971990792830567106115097513252284742232619520867153270036296340628592979833203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10069453311095681971990792830567106115097513252284742232619520867153270036296340628592979833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10069453311095681971990792830567106115097513252284742232619520867153270036296340628592979833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3365551486049546889401090497444175002162877203891658288445409174774748379277544765859016381437383 : Int) * 10069453311095681971990792830567106115097513252284742232619520867153270036296340628592979833203125 = (3365551486049546889401090497444175002162877203891658288445409174774748379277544765859016381437383 : Int) * 10069453311095681971990792830567106115097513252284742232619520867153270036296340628592979833203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G027082E0LogY ^ 2) * q11EdgeS004G027082E0LogH2)) = q11EdgeS004G027082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082E0LogY ^ 2) 1 4 q11EdgeS004G027082E0LogH2 q11EdgeS004G027082E0LogH1 q11EdgeS004G027082E0LogH2_exact hBridge32
theorem q11EdgeS004G027082E0LogH0_exact : hsum (q11EdgeS004G027082E0LogY ^ 2) 0 6 = q11EdgeS004G027082E0LogH0 := by
  have hBridge1 : q11EdgeS004G027082E0LogY = N3.frac (39473143967) (589228957855) := rfl
  have hInt2 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39473143967 : Int) * (39473143967 : Int) * (347190764774889366201025 : Int) = (1558129094639508497089 : Int) * 589228957855 * 589228957855 := rfl
  have hBridge6 : (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogY) = N3.frac (1558129094639508497089) (347190764774889366201025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082E0LogY ^ 2) = (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogY) := pow_two q11EdgeS004G027082E0LogY
  have hBridge8 : (q11EdgeS004G027082E0LogY ^ 2) = N3.frac (1558129094639508497089) (347190764774889366201025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082E0LogH0 = N3.frac (3501265159634272828088867819907325836103752662957695628041418581909370420306404599084103672714273631757632905398299481212) (3496021195944351795182255584286900808104716967308251980313236732829391680284541058817391400183313025801959051438408203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082E0LogH1 = N3.frac (3365551486049546889401090497444175002162877203891658288445409174774748379277544765859016381437383) (10069453311095681971990792830567106115097513252284742232619520867153270036296340628592979833203125) := rfl
  have hInt19 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10069453311095681971990792830567106115097513252284742232619520867153270036296340628592979833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3496021195944351795182255584286900808104716967308251980313236732829391680284541058817391400183313025801959051438408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1558129094639508497089 : Int) * (3365551486049546889401090497444175002162877203891658288445409174774748379277544765859016381437383 : Int) * (3496021195944351795182255584286900808104716967308251980313236732829391680284541058817391400183313025801959051438408203125 : Int) = (5243963689921032906612235620425027999035695649443647728181849079978740021863540266712272530960605955673853959891278087 : Int) * 347190764774889366201025 * 10069453311095681971990792830567106115097513252284742232619520867153270036296340628592979833203125 := rfl
  have hBridge23 : ((q11EdgeS004G027082E0LogY ^ 2) * q11EdgeS004G027082E0LogH1) = N3.frac (5243963689921032906612235620425027999035695649443647728181849079978740021863540266712272530960605955673853959891278087) (3496021195944351795182255584286900808104716967308251980313236732829391680284541058817391400183313025801959051438408203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3496021195944351795182255584286900808104716967308251980313236732829391680284541058817391400183313025801959051438408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3496021195944351795182255584286900808104716967308251980313236732829391680284541058817391400183313025801959051438408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3496021195944351795182255584286900808104716967308251980313236732829391680284541058817391400183313025801959051438408203125 + (5243963689921032906612235620425027999035695649443647728181849079978740021863540266712272530960605955673853959891278087 : Int) * 1) * (3496021195944351795182255584286900808104716967308251980313236732829391680284541058817391400183313025801959051438408203125 : Int) = (3501265159634272828088867819907325836103752662957695628041418581909370420306404599084103672714273631757632905398299481212 : Int) * 1 * 3496021195944351795182255584286900808104716967308251980313236732829391680284541058817391400183313025801959051438408203125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G027082E0LogY ^ 2) * q11EdgeS004G027082E0LogH1)) = N3.frac (3501265159634272828088867819907325836103752662957695628041418581909370420306404599084103672714273631757632905398299481212) (3496021195944351795182255584286900808104716967308251980313236732829391680284541058817391400183313025801959051438408203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3496021195944351795182255584286900808104716967308251980313236732829391680284541058817391400183313025801959051438408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3496021195944351795182255584286900808104716967308251980313236732829391680284541058817391400183313025801959051438408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3501265159634272828088867819907325836103752662957695628041418581909370420306404599084103672714273631757632905398299481212 : Int) * 3496021195944351795182255584286900808104716967308251980313236732829391680284541058817391400183313025801959051438408203125 = (3501265159634272828088867819907325836103752662957695628041418581909370420306404599084103672714273631757632905398299481212 : Int) * 3496021195944351795182255584286900808104716967308251980313236732829391680284541058817391400183313025801959051438408203125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G027082E0LogY ^ 2) * q11EdgeS004G027082E0LogH1)) = q11EdgeS004G027082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082E0LogY ^ 2) 0 5 q11EdgeS004G027082E0LogH1 q11EdgeS004G027082E0LogH0 q11EdgeS004G027082E0LogH1_exact hBridge32
theorem q11EdgeS004G027082E0LogP0_exact : (q11EdgeS004G027082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G027082E0LogP0 := by
  have hBridge1 : q11EdgeS004G027082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G027082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G027082E0LogP1_exact : (q11EdgeS004G027082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G027082E0LogP1 := by
  have hBridge1 : q11EdgeS004G027082E0LogP1 = N3.frac (1558129094639508497089) (347190764774889366201025) := rfl
  have hBridge2 : q11EdgeS004G027082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G027082E0LogY = N3.frac (39473143967) (589228957855) := rfl
  have hInt4 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39473143967 : Int) * (39473143967 : Int) * (347190764774889366201025 : Int) = (1558129094639508497089 : Int) * 589228957855 * 589228957855 := rfl
  have hBridge8 : (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogY) = N3.frac (1558129094639508497089) (347190764774889366201025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082E0LogY ^ 2) = (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogY) := pow_two q11EdgeS004G027082E0LogY
  have hBridge10 : (q11EdgeS004G027082E0LogY ^ 2) = N3.frac (1558129094639508497089) (347190764774889366201025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1558129094639508497089 : Int) * (347190764774889366201025 : Int) = (1558129094639508497089 : Int) * 1 * 347190764774889366201025 := rfl
  have hBridge15 : (q11EdgeS004G027082E0LogP0 * (q11EdgeS004G027082E0LogY ^ 2)) = N3.frac (1558129094639508497089) (347190764774889366201025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1558129094639508497089 : Int) * 347190764774889366201025 = (1558129094639508497089 : Int) * 347190764774889366201025 := rfl
  have hBridge19 : (q11EdgeS004G027082E0LogP0 * (q11EdgeS004G027082E0LogY ^ 2)) = q11EdgeS004G027082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082E0LogY ^ 2) 0 q11EdgeS004G027082E0LogP0 q11EdgeS004G027082E0LogP1 q11EdgeS004G027082E0LogP0_exact hBridge19
theorem q11EdgeS004G027082E0LogP2_exact : (q11EdgeS004G027082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G027082E0LogP2 := by
  have hBridge1 : q11EdgeS004G027082E0LogP2 = N3.frac (2427766275562134426758141532581031521473921) (120541427144972558734072824517626225640711050625) := rfl
  have hBridge2 : q11EdgeS004G027082E0LogP1 = N3.frac (1558129094639508497089) (347190764774889366201025) := rfl
  have hBridge3 : q11EdgeS004G027082E0LogY = N3.frac (39473143967) (589228957855) := rfl
  have hInt4 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39473143967 : Int) * (39473143967 : Int) * (347190764774889366201025 : Int) = (1558129094639508497089 : Int) * 589228957855 * 589228957855 := rfl
  have hBridge8 : (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogY) = N3.frac (1558129094639508497089) (347190764774889366201025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082E0LogY ^ 2) = (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogY) := pow_two q11EdgeS004G027082E0LogY
  have hBridge10 : (q11EdgeS004G027082E0LogY ^ 2) = N3.frac (1558129094639508497089) (347190764774889366201025) := hBridge9.trans hBridge8
  have hInt11 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (120541427144972558734072824517626225640711050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1558129094639508497089 : Int) * (1558129094639508497089 : Int) * (120541427144972558734072824517626225640711050625 : Int) = (2427766275562134426758141532581031521473921 : Int) * 347190764774889366201025 * 347190764774889366201025 := rfl
  have hBridge15 : (q11EdgeS004G027082E0LogP1 * (q11EdgeS004G027082E0LogY ^ 2)) = N3.frac (2427766275562134426758141532581031521473921) (120541427144972558734072824517626225640711050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (120541427144972558734072824517626225640711050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (120541427144972558734072824517626225640711050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2427766275562134426758141532581031521473921 : Int) * 120541427144972558734072824517626225640711050625 = (2427766275562134426758141532581031521473921 : Int) * 120541427144972558734072824517626225640711050625 := rfl
  have hBridge19 : (q11EdgeS004G027082E0LogP1 * (q11EdgeS004G027082E0LogY ^ 2)) = q11EdgeS004G027082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082E0LogY ^ 2) 1 q11EdgeS004G027082E0LogP1 q11EdgeS004G027082E0LogP2 q11EdgeS004G027082E0LogP1_exact hBridge19
theorem q11EdgeS004G027082E0LogP3_exact : (q11EdgeS004G027082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G027082E0LogP3 := by
  have hBridge1 : q11EdgeS004G027082E0LogP3 = N3.frac (3782773268937960017238972039177339764135248667764696248817915969) (41850870277519631507252433292574142954444490530095769317424092701890625) := rfl
  have hBridge2 : q11EdgeS004G027082E0LogP2 = N3.frac (2427766275562134426758141532581031521473921) (120541427144972558734072824517626225640711050625) := rfl
  have hBridge3 : q11EdgeS004G027082E0LogY = N3.frac (39473143967) (589228957855) := rfl
  have hInt4 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39473143967 : Int) * (39473143967 : Int) * (347190764774889366201025 : Int) = (1558129094639508497089 : Int) * 589228957855 * 589228957855 := rfl
  have hBridge8 : (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogY) = N3.frac (1558129094639508497089) (347190764774889366201025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082E0LogY ^ 2) = (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogY) := pow_two q11EdgeS004G027082E0LogY
  have hBridge10 : (q11EdgeS004G027082E0LogY ^ 2) = N3.frac (1558129094639508497089) (347190764774889366201025) := hBridge9.trans hBridge8
  have hInt11 : (120541427144972558734072824517626225640711050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (41850870277519631507252433292574142954444490530095769317424092701890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2427766275562134426758141532581031521473921 : Int) * (1558129094639508497089 : Int) * (41850870277519631507252433292574142954444490530095769317424092701890625 : Int) = (3782773268937960017238972039177339764135248667764696248817915969 : Int) * 120541427144972558734072824517626225640711050625 * 347190764774889366201025 := rfl
  have hBridge15 : (q11EdgeS004G027082E0LogP2 * (q11EdgeS004G027082E0LogY ^ 2)) = N3.frac (3782773268937960017238972039177339764135248667764696248817915969) (41850870277519631507252433292574142954444490530095769317424092701890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41850870277519631507252433292574142954444490530095769317424092701890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (41850870277519631507252433292574142954444490530095769317424092701890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3782773268937960017238972039177339764135248667764696248817915969 : Int) * 41850870277519631507252433292574142954444490530095769317424092701890625 = (3782773268937960017238972039177339764135248667764696248817915969 : Int) * 41850870277519631507252433292574142954444490530095769317424092701890625 := rfl
  have hBridge19 : (q11EdgeS004G027082E0LogP2 * (q11EdgeS004G027082E0LogY ^ 2)) = q11EdgeS004G027082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082E0LogY ^ 2) 2 q11EdgeS004G027082E0LogP2 q11EdgeS004G027082E0LogP3 q11EdgeS004G027082E0LogP2_exact hBridge19
theorem q11EdgeS004G027082E0LogP4_exact : (q11EdgeS004G027082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G027082E0LogP4 := by
  have hBridge1 : q11EdgeS004G027082E0LogP4 = N3.frac (5894049088756837631915742302700788452155822880676163790607348358920243520152283114241) (14530235658146727232309946364454698578784290407337290378960347571649740312115931642991312890625) := rfl
  have hBridge2 : q11EdgeS004G027082E0LogP3 = N3.frac (3782773268937960017238972039177339764135248667764696248817915969) (41850870277519631507252433292574142954444490530095769317424092701890625) := rfl
  have hBridge3 : q11EdgeS004G027082E0LogY = N3.frac (39473143967) (589228957855) := rfl
  have hInt4 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39473143967 : Int) * (39473143967 : Int) * (347190764774889366201025 : Int) = (1558129094639508497089 : Int) * 589228957855 * 589228957855 := rfl
  have hBridge8 : (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogY) = N3.frac (1558129094639508497089) (347190764774889366201025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082E0LogY ^ 2) = (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogY) := pow_two q11EdgeS004G027082E0LogY
  have hBridge10 : (q11EdgeS004G027082E0LogY ^ 2) = N3.frac (1558129094639508497089) (347190764774889366201025) := hBridge9.trans hBridge8
  have hInt11 : (41850870277519631507252433292574142954444490530095769317424092701890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14530235658146727232309946364454698578784290407337290378960347571649740312115931642991312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3782773268937960017238972039177339764135248667764696248817915969 : Int) * (1558129094639508497089 : Int) * (14530235658146727232309946364454698578784290407337290378960347571649740312115931642991312890625 : Int) = (5894049088756837631915742302700788452155822880676163790607348358920243520152283114241 : Int) * 41850870277519631507252433292574142954444490530095769317424092701890625 * 347190764774889366201025 := rfl
  have hBridge15 : (q11EdgeS004G027082E0LogP3 * (q11EdgeS004G027082E0LogY ^ 2)) = N3.frac (5894049088756837631915742302700788452155822880676163790607348358920243520152283114241) (14530235658146727232309946364454698578784290407337290378960347571649740312115931642991312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14530235658146727232309946364454698578784290407337290378960347571649740312115931642991312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14530235658146727232309946364454698578784290407337290378960347571649740312115931642991312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5894049088756837631915742302700788452155822880676163790607348358920243520152283114241 : Int) * 14530235658146727232309946364454698578784290407337290378960347571649740312115931642991312890625 = (5894049088756837631915742302700788452155822880676163790607348358920243520152283114241 : Int) * 14530235658146727232309946364454698578784290407337290378960347571649740312115931642991312890625 := rfl
  have hBridge19 : (q11EdgeS004G027082E0LogP3 * (q11EdgeS004G027082E0LogY ^ 2)) = q11EdgeS004G027082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082E0LogY ^ 2) 3 q11EdgeS004G027082E0LogP3 q11EdgeS004G027082E0LogP4 q11EdgeS004G027082E0LogP3_exact hBridge19
theorem q11EdgeS004G027082E0LogP5_exact : (q11EdgeS004G027082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G027082E0LogP5 := by
  have hBridge1 : q11EdgeS004G027082E0LogP5 = N3.frac (9183689370425511480241656239803487403923215980585918066915925494064092497846803111214305286454294402944449) (5044763630511330151778146586272584138679245263071070678662679268152080346730939478812974603439124135356362267587890625) := rfl
  have hBridge2 : q11EdgeS004G027082E0LogP4 = N3.frac (5894049088756837631915742302700788452155822880676163790607348358920243520152283114241) (14530235658146727232309946364454698578784290407337290378960347571649740312115931642991312890625) := rfl
  have hBridge3 : q11EdgeS004G027082E0LogY = N3.frac (39473143967) (589228957855) := rfl
  have hInt4 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39473143967 : Int) * (39473143967 : Int) * (347190764774889366201025 : Int) = (1558129094639508497089 : Int) * 589228957855 * 589228957855 := rfl
  have hBridge8 : (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogY) = N3.frac (1558129094639508497089) (347190764774889366201025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082E0LogY ^ 2) = (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogY) := pow_two q11EdgeS004G027082E0LogY
  have hBridge10 : (q11EdgeS004G027082E0LogY ^ 2) = N3.frac (1558129094639508497089) (347190764774889366201025) := hBridge9.trans hBridge8
  have hInt11 : (14530235658146727232309946364454698578784290407337290378960347571649740312115931642991312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5044763630511330151778146586272584138679245263071070678662679268152080346730939478812974603439124135356362267587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5894049088756837631915742302700788452155822880676163790607348358920243520152283114241 : Int) * (1558129094639508497089 : Int) * (5044763630511330151778146586272584138679245263071070678662679268152080346730939478812974603439124135356362267587890625 : Int) = (9183689370425511480241656239803487403923215980585918066915925494064092497846803111214305286454294402944449 : Int) * 14530235658146727232309946364454698578784290407337290378960347571649740312115931642991312890625 * 347190764774889366201025 := rfl
  have hBridge15 : (q11EdgeS004G027082E0LogP4 * (q11EdgeS004G027082E0LogY ^ 2)) = N3.frac (9183689370425511480241656239803487403923215980585918066915925494064092497846803111214305286454294402944449) (5044763630511330151778146586272584138679245263071070678662679268152080346730939478812974603439124135356362267587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5044763630511330151778146586272584138679245263071070678662679268152080346730939478812974603439124135356362267587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5044763630511330151778146586272584138679245263071070678662679268152080346730939478812974603439124135356362267587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9183689370425511480241656239803487403923215980585918066915925494064092497846803111214305286454294402944449 : Int) * 5044763630511330151778146586272584138679245263071070678662679268152080346730939478812974603439124135356362267587890625 = (9183689370425511480241656239803487403923215980585918066915925494064092497846803111214305286454294402944449 : Int) * 5044763630511330151778146586272584138679245263071070678662679268152080346730939478812974603439124135356362267587890625 := rfl
  have hBridge19 : (q11EdgeS004G027082E0LogP4 * (q11EdgeS004G027082E0LogY ^ 2)) = q11EdgeS004G027082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082E0LogY ^ 2) 4 q11EdgeS004G027082E0LogP4 q11EdgeS004G027082E0LogP5 q11EdgeS004G027082E0LogP4_exact hBridge19
theorem q11EdgeS004G027082E0LogP6_exact : (q11EdgeS004G027082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G027082E0LogP6 := by
  have hBridge1 : q11EdgeS004G027082E0LogP6 = N3.frac (14309373604191579984208574189137911867164199771780536240861990228848282467630663866411415762038389906006718696016155156345208961) (1751495342985776118332997157743562324015358057737288680960534563535656892908774411426508282703969967806637368442551854149703140525449462890625) := rfl
  have hBridge2 : q11EdgeS004G027082E0LogP5 = N3.frac (9183689370425511480241656239803487403923215980585918066915925494064092497846803111214305286454294402944449) (5044763630511330151778146586272584138679245263071070678662679268152080346730939478812974603439124135356362267587890625) := rfl
  have hBridge3 : q11EdgeS004G027082E0LogY = N3.frac (39473143967) (589228957855) := rfl
  have hInt4 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39473143967 : Int) * (39473143967 : Int) * (347190764774889366201025 : Int) = (1558129094639508497089 : Int) * 589228957855 * 589228957855 := rfl
  have hBridge8 : (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogY) = N3.frac (1558129094639508497089) (347190764774889366201025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082E0LogY ^ 2) = (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogY) := pow_two q11EdgeS004G027082E0LogY
  have hBridge10 : (q11EdgeS004G027082E0LogY ^ 2) = N3.frac (1558129094639508497089) (347190764774889366201025) := hBridge9.trans hBridge8
  have hInt11 : (5044763630511330151778146586272584138679245263071070678662679268152080346730939478812974603439124135356362267587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1751495342985776118332997157743562324015358057737288680960534563535656892908774411426508282703969967806637368442551854149703140525449462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9183689370425511480241656239803487403923215980585918066915925494064092497846803111214305286454294402944449 : Int) * (1558129094639508497089 : Int) * (1751495342985776118332997157743562324015358057737288680960534563535656892908774411426508282703969967806637368442551854149703140525449462890625 : Int) = (14309373604191579984208574189137911867164199771780536240861990228848282467630663866411415762038389906006718696016155156345208961 : Int) * 5044763630511330151778146586272584138679245263071070678662679268152080346730939478812974603439124135356362267587890625 * 347190764774889366201025 := rfl
  have hBridge15 : (q11EdgeS004G027082E0LogP5 * (q11EdgeS004G027082E0LogY ^ 2)) = N3.frac (14309373604191579984208574189137911867164199771780536240861990228848282467630663866411415762038389906006718696016155156345208961) (1751495342985776118332997157743562324015358057737288680960534563535656892908774411426508282703969967806637368442551854149703140525449462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1751495342985776118332997157743562324015358057737288680960534563535656892908774411426508282703969967806637368442551854149703140525449462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1751495342985776118332997157743562324015358057737288680960534563535656892908774411426508282703969967806637368442551854149703140525449462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14309373604191579984208574189137911867164199771780536240861990228848282467630663866411415762038389906006718696016155156345208961 : Int) * 1751495342985776118332997157743562324015358057737288680960534563535656892908774411426508282703969967806637368442551854149703140525449462890625 = (14309373604191579984208574189137911867164199771780536240861990228848282467630663866411415762038389906006718696016155156345208961 : Int) * 1751495342985776118332997157743562324015358057737288680960534563535656892908774411426508282703969967806637368442551854149703140525449462890625 := rfl
  have hBridge19 : (q11EdgeS004G027082E0LogP5 * (q11EdgeS004G027082E0LogY ^ 2)) = q11EdgeS004G027082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082E0LogY ^ 2) 5 q11EdgeS004G027082E0LogP5 q11EdgeS004G027082E0LogP6 q11EdgeS004G027082E0LogP5_exact hBridge19
def q11EdgeS004G027082E0LogPositive : QI := ⟨((104486431571 : Rat) / 68719476736), ((1671782905137 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G027082E0LogPositive_exact : logPos q11EdgeS004G027082E0LogArgument q11EdgeS004G027082E0LogK = q11EdgeS004G027082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G027082E0LogArgument q11EdgeS004G027082E0LogK q11EdgeS004G027082E0LogDown q11EdgeS004G027082E0LogUp q11EdgeS004G027082E0LogY q11EdgeS004G027082E0LogH0 q11EdgeS004G027082E0LogP6 q11EdgeS004G027082E0LogPositive
    q11EdgeS004G027082E0LogDown_exact q11EdgeS004G027082E0LogUp_exact q11EdgeS004G027082E0LogY_exact q11EdgeS004G027082E0LogH0_exact q11EdgeS004G027082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082E0LogDown = N3.frac (314351050911) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G027082E0LogUp = N3.frac (1257404203645) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G027082E0LogY = N3.frac (39473143967) (589228957855) := rfl
  have hBridge7 : q11EdgeS004G027082E0LogH0 = N3.frac (3501265159634272828088867819907325836103752662957695628041418581909370420306404599084103672714273631757632905398299481212) (3496021195944351795182255584286900808104716967308251980313236732829391680284541058817391400183313025801959051438408203125) := rfl
  have hBridge8 : q11EdgeS004G027082E0LogP6 = N3.frac (14309373604191579984208574189137911867164199771780536240861990228848282467630663866411415762038389906006718696016155156345208961) (1751495342985776118332997157743562324015358057737288680960534563535656892908774411426508282703969967806637368442551854149703140525449462890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (314351050911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314351050910 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G027082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (589228957855 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 589228957854 rfl
  have hInt15 : (0 : Int) * 589228957855 ≤ (39473143967 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39473143967 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G027082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3496021195944351795182255584286900808104716967308251980313236732829391680284541058817391400183313025801959051438408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2059956925925281160848738867717624676487299716356777418901708456546967525287667477953929793479652790154535057496437604247426904296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39473143967 : Int) * (3501265159634272828088867819907325836103752662957695628041418581909370420306404599084103672714273631757632905398299481212 : Int) * (2059956925925281160848738867717624676487299716356777418901708456546967525287667477953929793479652790154535057496437604247426904296875 : Int) = (138205943712884888410508120925235301326502075213888747556245397922617560347086008991797740614203972722200986925923566898862687648004 : Int) * 589228957855 * 3496021195944351795182255584286900808104716967308251980313236732829391680284541058817391400183313025801959051438408203125 := rfl
  have hBridge21 : (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogH0) = N3.frac (138205943712884888410508120925235301326502075213888747556245397922617560347086008991797740614203972722200986925923566898862687648004) (2059956925925281160848738867717624676487299716356777418901708456546967525287667477953929793479652790154535057496437604247426904296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2059956925925281160848738867717624676487299716356777418901708456546967525287667477953929793479652790154535057496437604247426904296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2059956925925281160848738867717624676487299716356777418901708456546967525287667477953929793479652790154535057496437604247426904296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (138205943712884888410508120925235301326502075213888747556245397922617560347086008991797740614203972722200986925923566898862687648004 : Int) * (2059956925925281160848738867717624676487299716356777418901708456546967525287667477953929793479652790154535057496437604247426904296875 : Int) = (276411887425769776821016241850470602653004150427777495112490795845235120694172017983595481228407945444401973851847133797725375296008 : Int) * 1 * 2059956925925281160848738867717624676487299716356777418901708456546967525287667477953929793479652790154535057496437604247426904296875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogH0)) = N3.frac (276411887425769776821016241850470602653004150427777495112490795845235120694172017983595481228407945444401973851847133797725375296008) (2059956925925281160848738867717624676487299716356777418901708456546967525287667477953929793479652790154535057496437604247426904296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1751495342985776118332997157743562324015358057737288680960534563535656892908774411426508282703969967806637368442551854149703140525449462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1032031775635394646293699075115916271514811267375219528855663361255822395141484486030132479339185945601922836759304493457427538649431204124512464599609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39473143967 : Int) * (14309373604191579984208574189137911867164199771780536240861990228848282467630663866411415762038389906006718696016155156345208961 : Int) * (1032031775635394646293699075115916271514811267375219528855663361255822395141484486030132479339185945601922836759304493457427538649431204124512464599609375 : Int) = (564835964355843911365860635523641082750330237619841650964006328481475530445467212182642670027234378140682805157116201844223826868251488287 : Int) * 589228957855 * 1751495342985776118332997157743562324015358057737288680960534563535656892908774411426508282703969967806637368442551854149703140525449462890625 := rfl
  have hBridge31 : (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogP6) = N3.frac (564835964355843911365860635523641082750330237619841650964006328481475530445467212182642670027234378140682805157116201844223826868251488287) (1032031775635394646293699075115916271514811267375219528855663361255822395141484486030132479339185945601922836759304493457427538649431204124512464599609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (589228957855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (39473143967 : Int) * (39473143967 : Int) * (347190764774889366201025 : Int) = (1558129094639508497089 : Int) * 589228957855 * 589228957855 := rfl
  have hBridge36 : (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogY) = N3.frac (1558129094639508497089) (347190764774889366201025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G027082E0LogY ^ 2) = (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogY) := pow_two q11EdgeS004G027082E0LogY
  have hBridge38 : (q11EdgeS004G027082E0LogY ^ 2) = N3.frac (1558129094639508497089) (347190764774889366201025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 347190764774889366201025 - (1558129094639508497089 : Int) * 1) * (347190764774889366201025 : Int) = (345632635680249857703936 : Int) * 1 * 347190764774889366201025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G027082E0LogY ^ 2)) = N3.frac (345632635680249857703936) (347190764774889366201025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1032031775635394646293699075115916271514811267375219528855663361255822395141484486030132479339185945601922836759304493457427538649431204124512464599609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (347190764774889366201025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1027400204466580297946491186488378622675038803961004787935207089697189221931261270328206321425669698571089285912751197002578068448151189271347200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (345632635680249857703936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (564835964355843911365860635523641082750330237619841650964006328481475530445467212182642670027234378140682805157116201844223826868251488287 : Int) * 347190764774889366201025 * (1027400204466580297946491186488378622675038803961004787935207089697189221931261270328206321425669698571089285912751197002578068448151189271347200000000000 : Int) = (564835964355843911365860635523641082750330237619841650964006328481475530445467212182642670027234378140682805157116201844223826868251488287 : Int) * 1032031775635394646293699075115916271514811267375219528855663361255822395141484486030132479339185945601922836759304493457427538649431204124512464599609375 * (345632635680249857703936 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogP6) / ((1 : Rat) - (q11EdgeS004G027082E0LogY ^ 2))) = N3.frac (564835964355843911365860635523641082750330237619841650964006328481475530445467212182642670027234378140682805157116201844223826868251488287) (1027400204466580297946491186488378622675038803961004787935207089697189221931261270328206321425669698571089285912751197002578068448151189271347200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1027400204466580297946491186488378622675038803961004787935207089697189221931261270328206321425669698571089285912751197002578068448151189271347200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (513700102233290148973245593244189311337519401980502393967603544848594610965630635164103160712834849285544642956375598501289034224075594635673600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (564835964355843911365860635523641082750330237619841650964006328481475530445467212182642670027234378140682805157116201844223826868251488287 : Int) * (513700102233290148973245593244189311337519401980502393967603544848594610965630635164103160712834849285544642956375598501289034224075594635673600000000000 : Int) = (564835964355843911365860635523641082750330237619841650964006328481475530445467212182642670027234378140682805157116201844223826868251488287 : Int) * 1 * 1027400204466580297946491186488378622675038803961004787935207089697189221931261270328206321425669698571089285912751197002578068448151189271347200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogP6) / ((1 : Rat) - (q11EdgeS004G027082E0LogY ^ 2)))) = N3.frac (564835964355843911365860635523641082750330237619841650964006328481475530445467212182642670027234378140682805157116201844223826868251488287) (513700102233290148973245593244189311337519401980502393967603544848594610965630635164103160712834849285544642956375598501289034224075594635673600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G027082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G027082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G027082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G027082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1257404203645 : Int) * 274877906944 - (314351050911 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS004G027082E0LogUp - q11EdgeS004G027082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1257404203644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (314351050911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1257404203644 : Int) = (1 : Int) * 1099511627776 * (314351050911 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G027082E0LogUp - q11EdgeS004G027082E0LogDown) / q11EdgeS004G027082E0LogDown) = N3.frac (1) (1257404203644) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2059956925925281160848738867717624676487299716356777418901708456546967525287667477953929793479652790154535057496437604247426904296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (513700102233290148973245593244189311337519401980502393967603544848594610965630635164103160712834849285544642956375598501289034224075594635673600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (118664723615890024412819732039407730918966981857496053006516418860025355133060676722907830124664850184960812522922763253797766905761462360840601600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((276411887425769776821016241850470602653004150427777495112490795845235120694172017983595481228407945444401973851847133797725375296008 : Int) * 513700102233290148973245593244189311337519401980502393967603544848594610965630635164103160712834849285544642956375598501289034224075594635673600000000000 - (564835964355843911365860635523641082750330237619841650964006328481475530445467212182642670027234378140682805157116201844223826868251488287 : Int) * 2059956925925281160848738867717624676487299716356777418901708456546967525287667477953929793479652790154535057496437604247426904296875) * (118664723615890024412819732039407730918966981857496053006516418860025355133060676722907830124664850184960812522922763253797766905761462360840601600000000000 : Int) = (15922828197386756515403239505546527338648985245401864828294622265720912072390355706925330236871086333152533395830956855487455087333968562378724176443986951 : Int) * 2059956925925281160848738867717624676487299716356777418901708456546967525287667477953929793479652790154535057496437604247426904296875 * 513700102233290148973245593244189311337519401980502393967603544848594610965630635164103160712834849285544642956375598501289034224075594635673600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogP6) / ((1 : Rat) - (q11EdgeS004G027082E0LogY ^ 2))))) = N3.frac (15922828197386756515403239505546527338648985245401864828294622265720912072390355706925330236871086333152533395830956855487455087333968562378724176443986951) (118664723615890024412819732039407730918966981857496053006516418860025355133060676722907830124664850184960812522922763253797766905761462360840601600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G027082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (118664723615890024412819732039407730918966981857496053006516418860025355133060676722907830124664850184960812522922763253797766905761462360840601600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1158835191561426019656442695697341122255536932202109892641761902929935108721295671122146778561180177587507934794167609900368817439076780867584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((15922828197386756515403239505546527338648985245401864828294622265720912072390355706925330236871086333152533395830956855487455087333968562378724176443986951 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 118664723615890024412819732039407730918966981857496053006516418860025355133060676722907830124664850184960812522922763253797766905761462360840601600000000000) * (1158835191561426019656442695697341122255536932202109892641761902929935108721295671122146778561180177587507934794167609900368817439076780867584000000000000000000000 : Int) = (1761983060643998188507052727381336129379969822991764215370057447089373338887546534868844507873243496651012998611912284825956817188150311712351801531265067238836431 : Int) * 118664723615890024412819732039407730918966981857496053006516418860025355133060676722907830124664850184960812522922763253797766905761462360840601600000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogP6) / ((1 : Rat) - (q11EdgeS004G027082E0LogY ^ 2))))) + ((q11EdgeS004G027082E0LogK : Rat) * L2.lo)) = N3.frac (1761983060643998188507052727381336129379969822991764215370057447089373338887546534868844507873243496651012998611912284825956817188150311712351801531265067238836431) (1158835191561426019656442695697341122255536932202109892641761902929935108721295671122146778561180177587507934794167609900368817439076780867584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2059956925925281160848738867717624676487299716356777418901708456546967525287667477953929793479652790154535057496437604247426904296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (513700102233290148973245593244189311337519401980502393967603544848594610965630635164103160712834849285544642956375598501289034224075594635673600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (23732944723178004882563946407881546183793396371499210601303283772005071026612135344581566024932970036992162504584552650759553381152292472168120320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((276411887425769776821016241850470602653004150427777495112490795845235120694172017983595481228407945444401973851847133797725375296008 : Int) * 513700102233290148973245593244189311337519401980502393967603544848594610965630635164103160712834849285544642956375598501289034224075594635673600000000000 + (564835964355843911365860635523641082750330237619841650964006328481475530445467212182642670027234378140682805157116201844223826868251488287 : Int) * 2059956925925281160848738867717624676487299716356777418901708456546967525287667477953929793479652790154535057496437604247426904296875) * (23732944723178004882563946407881546183793396371499210601303283772005071026612135344581566024932970036992162504584552650759553381152292472168120320000000000 : Int) = (3184565639477403493923754381086715673252519433516419096172880526512731488662822829724079208544622942813217195622731570188687535003844118757347461726315109 : Int) * 2059956925925281160848738867717624676487299716356777418901708456546967525287667477953929793479652790154535057496437604247426904296875 * 513700102233290148973245593244189311337519401980502393967603544848594610965630635164103160712834849285544642956375598501289034224075594635673600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogP6) / ((1 : Rat) - (q11EdgeS004G027082E0LogY ^ 2))))) = N3.frac (3184565639477403493923754381086715673252519433516419096172880526512731488662822829724079208544622942813217195622731570188687535003844118757347461726315109) (23732944723178004882563946407881546183793396371499210601303283772005071026612135344581566024932970036992162504584552650759553381152292472168120320000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (23732944723178004882563946407881546183793396371499210601303283772005071026612135344581566024932970036992162504584552650759553381152292472168120320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1257404203644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (23732944723178004882563946407881546183793396371499210601303283772005071026612135344581566024932970036992162504584552650759553381152292472168120320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((3184565639477403493923754381086715673252519433516419096172880526512731488662822829724079208544622942813217195622731570188687535003844118757347461726315109 : Int) * 1257404203644 + (1 : Int) * 23732944723178004882563946407881546183793396371499210601303283772005071026612135344581566024932970036992162504584552650759553381152292472168120320000000000) * (23732944723178004882563946407881546183793396371499210601303283772005071026612135344581566024932970036992162504584552650759553381152292472168120320000000000 : Int) = (3184565639496278048863525638954342871203860805566158898713899055114617632789534003290126322805817458989590833543049178419157250516905002482372741726315109 : Int) * 23732944723178004882563946407881546183793396371499210601303283772005071026612135344581566024932970036992162504584552650759553381152292472168120320000000000 * 1257404203644 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogP6) / ((1 : Rat) - (q11EdgeS004G027082E0LogY ^ 2))))) + ((q11EdgeS004G027082E0LogUp - q11EdgeS004G027082E0LogDown) / q11EdgeS004G027082E0LogDown)) = N3.frac (3184565639496278048863525638954342871203860805566158898713899055114617632789534003290126322805817458989590833543049178419157250516905002482372741726315109) (23732944723178004882563946407881546183793396371499210601303283772005071026612135344581566024932970036992162504584552650759553381152292472168120320000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G027082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (23732944723178004882563946407881546183793396371499210601303283772005071026612135344581566024932970036992162504584552650759553381152292472168120320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1158835191561426019656442695697341122255536932202109892641761902929935108721295671122146778561180177587507934794167609900368817439076780867584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((3184565639496278048863525638954342871203860805566158898713899055114617632789534003290126322805817458989590833543049178419157250516905002482372741726315109 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 23732944723178004882563946407881546183793396371499210601303283772005071026612135344581566024932970036992162504584552650759553381152292472168120320000000000) * (1158835191561426019656442695697341122255536932202109892641761902929935108721295671122146778561180177587507934794167609900368817439076780867584000000000000000000000 : Int) = (1761983060644922346018299974807673698385789727742816413877018452690615215816944456228662399351994691135790698144467155304260067093388612264507417410162640663852849 : Int) * 23732944723178004882563946407881546183793396371499210601303283772005071026612135344581566024932970036992162504584552650759553381152292472168120320000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogP6) / ((1 : Rat) - (q11EdgeS004G027082E0LogY ^ 2))))) + ((q11EdgeS004G027082E0LogUp - q11EdgeS004G027082E0LogDown) / q11EdgeS004G027082E0LogDown)) + ((q11EdgeS004G027082E0LogK : Rat) * L2.hi)) = N3.frac (1761983060644922346018299974807673698385789727742816413877018452690615215816944456228662399351994691135790698144467155304260067093388612264507417410162640663852849) (1158835191561426019656442695697341122255536932202109892641761902929935108721295671122146778561180177587507934794167609900368817439076780867584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1158835191561426019656442695697341122255536932202109892641761902929935108721295671122146778561180177587507934794167609900368817439076780867584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1671782905136 : Int) * 1158835191561426019656442695697341122255536932202109892641761902929935108721295671122146778561180177587507934794167609900368817439076780867584000000000000000000000 ≤ (1761983060643998188507052727381336129379969822991764215370057447089373338887546534868844507873243496651012998611912284825956817188150311712351801531265067238836431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27107953996029087105104741209880209048916454149518062053326873972684349988204947934125479580895610473321724966987787062604080837285137295919436299134013020307456 rfl
  have hInt114 : (1761983060643998188507052727381336129379969822991764215370057447089373338887546534868844507873243496651012998611912284825956817188150311712351801531265067238836431 : Int) * 1099511627776 < ((1671782905136 : Int)+1) * 1158835191561426019656442695697341122255536932202109892641761902929935108721295671122146778561180177587507934794167609900368817439076780867584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1131727237565396932551337954487460913206620478052591830588435028957250758733090723188021298980284567114186209827179822837764736601791643571664563700865986979692543 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogP6) / ((1 : Rat) - (q11EdgeS004G027082E0LogY ^ 2))))) + ((q11EdgeS004G027082E0LogK : Rat) * L2.lo))) = N3.frac (1671782905136) 1099511627776 := root129_rdn_cert (1671782905136 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1158835191561426019656442695697341122255536932202109892641761902929935108721295671122146778561180177587507934794167609900368817439076780867584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1671782905137 : Int)-1) * 1158835191561426019656442695697341122255536932202109892641761902929935108721295671122146778561180177587507934794167609900368817439076780867584000000000000000000000 < (1761983060644922346018299974807673698385789727742816413877018452690615215816944456228662399351994691135790698144467155304260067093388612264507417410162640663852849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1043229883508907132836951892861649699379595283281690197632636543712453491952414206663971043243177677017361668603041780922085670117825937962383281215415247725133823 rfl
  have hInt118 : (1761983060644922346018299974807673698385789727742816413877018452690615215816944456228662399351994691135790698144467155304260067093388612264507417410162640663852849 : Int) * 1099511627776 ≤ (1671782905137 : Int) * 1158835191561426019656442695697341122255536932202109892641761902929935108721295671122146778561180177587507934794167609900368817439076780867584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115605308052518886819490802835691422875941648920419695009125359217481616768881464458175735318002500570146266191125828978283147321250842905200718784584752274866176 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogP6) / ((1 : Rat) - (q11EdgeS004G027082E0LogY ^ 2))))) + ((q11EdgeS004G027082E0LogUp - q11EdgeS004G027082E0LogDown) / q11EdgeS004G027082E0LogDown)) + ((q11EdgeS004G027082E0LogK : Rat) * L2.hi))) = N3.frac (1671782905137) 1099511627776 := root129_rup_cert (1671782905137 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G027082E0LogPositive.lo = N3.frac (104486431571) (68719476736) := rfl
  have hBridge121 : q11EdgeS004G027082E0LogPositive.hi = N3.frac (1671782905137) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1671782905136 : Int) * 68719476736 = (104486431571 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogP6) / ((1 : Rat) - (q11EdgeS004G027082E0LogY ^ 2))))) + ((q11EdgeS004G027082E0LogK : Rat) * L2.lo))) = q11EdgeS004G027082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1671782905137 : Int) * 1099511627776 = (1671782905137 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G027082E0LogY * q11EdgeS004G027082E0LogP6) / ((1 : Rat) - (q11EdgeS004G027082E0LogY ^ 2))))) + ((q11EdgeS004G027082E0LogUp - q11EdgeS004G027082E0LogDown) / q11EdgeS004G027082E0LogDown)) + ((q11EdgeS004G027082E0LogK : Rat) * L2.hi))) = q11EdgeS004G027082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G027082E0LogValue : QI := ⟨((104486431571 : Rat) / 68719476736), ((1671782905137 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G027082E0LogValue_exact : logI q11EdgeS004G027082E0LogArgument = q11EdgeS004G027082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G027082E0LogArgument q11EdgeS004G027082E0LogK q11EdgeS004G027082E0LogPositive q11EdgeS004G027082E0LogValue q11EdgeS004G027082E0LogK_exact q11EdgeS004G027082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082E0LogArgument = N3.frac (169285770064256655666986359963923727577585201) (37007127871676469940066328070505530025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37007127871676469940066328070505530025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37007127871676469940066328070505530024999999 rfl
  have hInt7 : (0 : Int) * 37007127871676469940066328070505530025000000 < (169285770064256655666986359963923727577585201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 169285770064256655666986359963923727577585200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G027082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082E0LogPositive.lo = N3.frac (104486431571) (68719476736) := rfl
  have hBridge10 : q11EdgeS004G027082E0LogPositive.hi = N3.frac (1671782905137) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G027082E0LogValue.lo = N3.frac (104486431571) (68719476736) := rfl
  have hBridge12 : q11EdgeS004G027082E0LogValue.hi = N3.frac (1671782905137) (1099511627776) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (104486431571 : Int) * 68719476736 = (104486431571 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS004G027082E0LogPositive.lo = q11EdgeS004G027082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1671782905137 : Int) * 1099511627776 = (1671782905137 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G027082E0LogPositive.hi = q11EdgeS004G027082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G027082E0AtanMagnitude : Rat := ((11869281068889269412601 : Rat) / 5329722035150000000000)
def q11EdgeS004G027082E0AtanReduced : Rat := ((5329722035150000000000 : Rat) / 11869281068889269412601)
def q11EdgeS004G027082E0AtanRatio : Rat := ((-1209836998589269412601 : Rat) / 29068284172928538825202)
def q11EdgeS004G027082E0AtanDown : Rat := ((-45762241753 : Rat) / 1099511627776)
def q11EdgeS004G027082E0AtanUp : Rat := ((-5720280219 : Rat) / 137438953472)
def q11EdgeS004G027082E0AtanIndex : Nat := 2
theorem q11EdgeS004G027082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G027082E0AtanArgument = q11EdgeS004G027082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G027082E0AtanArgument = N3.frac (11869281068889269412601) (5329722035150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt5 : (0 : Int) * 5329722035150000000000 ≤ (11869281068889269412601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11869281068889269412601 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G027082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G027082E0AtanMagnitude = N3.frac (11869281068889269412601) (5329722035150000000000) := rfl
  have hInt8 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11869281068889269412601 : Int) * 5329722035150000000000 = (11869281068889269412601 : Int) * 5329722035150000000000 := rfl
  have hBridge11 : q11EdgeS004G027082E0AtanArgument = q11EdgeS004G027082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G027082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G027082E0AtanMagnitude = q11EdgeS004G027082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G027082E0AtanMagnitude = N3.frac (11869281068889269412601) (5329722035150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt5 : (1 : Int) * 5329722035150000000000 < (11869281068889269412601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6539559033739269412600 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G027082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11869281068889269412601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11869281068889269412601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5329722035150000000000 * (11869281068889269412601 : Int) = (5329722035150000000000 : Int) * 1 * (11869281068889269412601 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G027082E0AtanMagnitude) = N3.frac (5329722035150000000000) (11869281068889269412601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G027082E0AtanReduced = N3.frac (5329722035150000000000) (11869281068889269412601) := rfl
  have hInt14 : (11869281068889269412601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11869281068889269412601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5329722035150000000000 : Int) * 11869281068889269412601 = (5329722035150000000000 : Int) * 11869281068889269412601 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G027082E0AtanMagnitude) = q11EdgeS004G027082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G027082E0AtanIndex_exact : atIdx q11EdgeS004G027082E0AtanReduced = q11EdgeS004G027082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G027082E0AtanReduced = N3.frac (5329722035150000000000) (11869281068889269412601) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (11869281068889269412601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11869281068889269412600 rfl
  have hInt12 : (1 : Int) * 11869281068889269412601 ≤ (5329722035150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30768495212310730587399 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G027082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (11869281068889269412601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11869281068889269412600 rfl
  have hInt24 : (3 : Int) * 11869281068889269412601 ≤ (5329722035150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7029933074532191762197 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G027082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (11869281068889269412601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11869281068889269412600 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (5329722035150000000000 : Int) * 8 < (5 : Int) * 11869281068889269412601 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16708629063246347063004 rfl
  have hBridge37 : q11EdgeS004G027082E0AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G027082E0AtanIndex]
theorem q11EdgeS004G027082E0AtanRatio_exact : (q11EdgeS004G027082E0AtanReduced - (q11EdgeS004G027082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G027082E0AtanReduced * ((q11EdgeS004G027082E0AtanIndex : Rat) / 4)) = q11EdgeS004G027082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G027082E0AtanReduced = N3.frac (5329722035150000000000) (11869281068889269412601) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G027082E0AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G027082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G027082E0AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G027082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11869281068889269412601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23738562137778538825202 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5329722035150000000000 : Int) * 2 - (1 : Int) * 11869281068889269412601) * (23738562137778538825202 : Int) = (-1209836998589269412601 : Int) * 11869281068889269412601 * 2 := rfl
  have hBridge16 : (q11EdgeS004G027082E0AtanReduced - ((q11EdgeS004G027082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1209836998589269412601) (23738562137778538825202) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11869281068889269412601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11869281068889269412601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5329722035150000000000 : Int) * (1 : Int) * (11869281068889269412601 : Int) = (2664861017575000000000 : Int) * 11869281068889269412601 * 2 := rfl
  have hBridge22 : (q11EdgeS004G027082E0AtanReduced * ((q11EdgeS004G027082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (2664861017575000000000) (11869281068889269412601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11869281068889269412601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11869281068889269412601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 11869281068889269412601 + (2664861017575000000000 : Int) * 1) * (11869281068889269412601 : Int) = (14534142086464269412601 : Int) * 1 * 11869281068889269412601 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G027082E0AtanReduced * ((q11EdgeS004G027082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (14534142086464269412601) (11869281068889269412601) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (23738562137778538825202 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11869281068889269412601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29068284172928538825202 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14534142086464269412601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1209836998589269412601 : Int) * 11869281068889269412601 * (29068284172928538825202 : Int) = (-1209836998589269412601 : Int) * 23738562137778538825202 * (14534142086464269412601 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G027082E0AtanReduced - ((q11EdgeS004G027082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G027082E0AtanReduced * ((q11EdgeS004G027082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1209836998589269412601) (29068284172928538825202) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G027082E0AtanRatio = N3.frac (-1209836998589269412601) (29068284172928538825202) := rfl
  have hInt35 : (29068284172928538825202 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29068284172928538825202 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1209836998589269412601 : Int) * 29068284172928538825202 = (-1209836998589269412601 : Int) * 29068284172928538825202 := rfl
  have hBridge38 : ((q11EdgeS004G027082E0AtanReduced - ((q11EdgeS004G027082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G027082E0AtanReduced * ((q11EdgeS004G027082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G027082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G027082E0AtanDown_exact : rdn q11EdgeS004G027082E0AtanRatio = q11EdgeS004G027082E0AtanDown := by
  have hBridge1 : q11EdgeS004G027082E0AtanRatio = N3.frac (-1209836998589269412601) (29068284172928538825202) := rfl
  have hInt2 : 0 < (29068284172928538825202 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-45762241753 : Int) * 29068284172928538825202 ≤ (-1209836998589269412601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3941624216407657053730 rfl
  have hInt4 : (-1209836998589269412601 : Int) * 1099511627776 < ((-45762241753 : Int)+1) * 29068284172928538825202 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25126659956520881771471 rfl
  have hBridge5 : (rdn q11EdgeS004G027082E0AtanRatio) = N3.frac (-45762241753) 1099511627776 := root129_rdn_cert (-45762241753 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G027082E0AtanDown = N3.frac (-45762241753) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-45762241753 : Int) * 1099511627776 = (-45762241753 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G027082E0AtanRatio) = q11EdgeS004G027082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G027082E0AtanUp_exact : rup q11EdgeS004G027082E0AtanRatio = q11EdgeS004G027082E0AtanUp := by
  have hBridge1 : q11EdgeS004G027082E0AtanRatio = N3.frac (-1209836998589269412601) (29068284172928538825202) := rfl
  have hInt2 : 0 < (29068284172928538825202 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-45762241752 : Int)-1) * 29068284172928538825202 < (-1209836998589269412601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3941624216407657053729 rfl
  have hInt4 : (-1209836998589269412601 : Int) * 1099511627776 ≤ (-45762241752 : Int) * 29068284172928538825202 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25126659956520881771472 rfl
  have hBridge5 : (rup q11EdgeS004G027082E0AtanRatio) = N3.frac (-45762241752) 1099511627776 := root129_rup_cert (-45762241752 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G027082E0AtanUp = N3.frac (-5720280219) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-45762241752 : Int) * 137438953472 = (-5720280219 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G027082E0AtanRatio) = q11EdgeS004G027082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G027082E0AtanH0 : Rat := ((8942334705704364992604149503688890850423727007492082162865191625155615483793307699413969597345805628629101812293359191601973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G027082E0AtanH1 : Rat := ((2464504025182319120449012174026374076621133022775490553607325508131332171252804219645306691959280763 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G027082E0AtanH2 : Rat := ((1222912031701057016641501681007527339011442370845408026678001015563211110613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G027082E0AtanH3 : Rat := ((144493996593761454163646482789204663589968132945759 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G027082E0AtanH4 : Rat := ((13279336370828580773150855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G027082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G027082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G027082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G027082E0AtanP1 : Rat := ((2094182770260016513009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G027082E0AtanP2 : Rat := ((4385601475253917102985465896897359466234081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G027082E0AtanP3 : Rat := ((9184251046703663375123127969691674638802347337374173218575659729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G027082E0AtanP4 : Rat := ((19233500299749334067826046177179046891733956305923516519964678768443066758376285914561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G027082E0AtanP5 : Rat := ((40278464939525918404713695382558705229868817084844640498306590902430712436566753905322541320190553719024049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G027082E0AtanP6 : Rat := ((84350467288877336294508099014354910108259704909471655871302824768181013039335130373340374779476310834661851776877259967592353441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G027082E0AtanH6_exact : hsum (-q11EdgeS004G027082E0AtanDown ^ 2) 6 0 = q11EdgeS004G027082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G027082E0AtanDown = N3.frac (-45762241753) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45762241753 : Int) * (-45762241753 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2094182770260016513009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082E0AtanDown * q11EdgeS004G027082E0AtanDown) = N3.frac (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082E0AtanDown ^ 2) = (q11EdgeS004G027082E0AtanDown * q11EdgeS004G027082E0AtanDown) := pow_two q11EdgeS004G027082E0AtanDown
  have hBridge8 : (q11EdgeS004G027082E0AtanDown ^ 2) = N3.frac (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082E0AtanDown ^ 2)) = N3.frac (-2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G027082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G027082E0AtanH5_exact : hsum (-q11EdgeS004G027082E0AtanDown ^ 2) 5 1 = q11EdgeS004G027082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G027082E0AtanDown = N3.frac (-45762241753) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45762241753 : Int) * (-45762241753 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2094182770260016513009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082E0AtanDown * q11EdgeS004G027082E0AtanDown) = N3.frac (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082E0AtanDown ^ 2) = (q11EdgeS004G027082E0AtanDown * q11EdgeS004G027082E0AtanDown) := pow_two q11EdgeS004G027082E0AtanDown
  have hBridge8 : (q11EdgeS004G027082E0AtanDown ^ 2) = N3.frac (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082E0AtanDown ^ 2)) = N3.frac (-2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2094182770260016513009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G027082E0AtanDown ^ 2)) * q11EdgeS004G027082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G027082E0AtanDown ^ 2)) * q11EdgeS004G027082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G027082E0AtanDown ^ 2)) * q11EdgeS004G027082E0AtanH6)) = q11EdgeS004G027082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082E0AtanDown ^ 2) 5 0 q11EdgeS004G027082E0AtanH6 q11EdgeS004G027082E0AtanH5 q11EdgeS004G027082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bc08228d9265f9c5 : q11EdgeS004G027082E0AtanH4 = N3.frac (13279336370828580773150855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G027082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082E0AtanH4_exact : hsum (-q11EdgeS004G027082E0AtanDown ^ 2) 4 2 = q11EdgeS004G027082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G027082E0AtanDown = N3.frac (-45762241753) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45762241753 : Int) * (-45762241753 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2094182770260016513009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082E0AtanDown * q11EdgeS004G027082E0AtanDown) = N3.frac (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082E0AtanDown ^ 2) = (q11EdgeS004G027082E0AtanDown * q11EdgeS004G027082E0AtanDown) := pow_two q11EdgeS004G027082E0AtanDown
  have hBridge8 : (q11EdgeS004G027082E0AtanDown ^ 2) = N3.frac (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082E0AtanDown ^ 2)) = N3.frac (-2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082E0AtanH4 = N3.frac (13279336370828580773150855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bc08228d9265f9c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2094182770260016513009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2094182770260016513009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G027082E0AtanDown ^ 2)) * q11EdgeS004G027082E0AtanH5) = N3.frac (-2094182770260016513009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2094182770260016513009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13279336370828580773150855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G027082E0AtanDown ^ 2)) * q11EdgeS004G027082E0AtanH5)) = N3.frac (13279336370828580773150855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13279336370828580773150855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13279336370828580773150855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G027082E0AtanDown ^ 2)) * q11EdgeS004G027082E0AtanH5)) = q11EdgeS004G027082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082E0AtanDown ^ 2) 4 1 q11EdgeS004G027082E0AtanH5 q11EdgeS004G027082E0AtanH4 q11EdgeS004G027082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7534a8161ea46dee : q11EdgeS004G027082E0AtanH3 = N3.frac (144493996593761454163646482789204663589968132945759) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G027082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082E0AtanH3_exact : hsum (-q11EdgeS004G027082E0AtanDown ^ 2) 3 3 = q11EdgeS004G027082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G027082E0AtanDown = N3.frac (-45762241753) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45762241753 : Int) * (-45762241753 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2094182770260016513009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082E0AtanDown * q11EdgeS004G027082E0AtanDown) = N3.frac (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082E0AtanDown ^ 2) = (q11EdgeS004G027082E0AtanDown * q11EdgeS004G027082E0AtanDown) := pow_two q11EdgeS004G027082E0AtanDown
  have hBridge8 : (q11EdgeS004G027082E0AtanDown ^ 2) = N3.frac (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082E0AtanDown ^ 2)) = N3.frac (-2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082E0AtanH3 = N3.frac (144493996593761454163646482789204663589968132945759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7534a8161ea46dee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082E0AtanH4 = N3.frac (13279336370828580773150855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bc08228d9265f9c5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2094182770260016513009 : Int) * (13279336370828580773150855 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-27809357428276391216902235672479336567026972695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082E0AtanDown ^ 2)) * q11EdgeS004G027082E0AtanH4) = N3.frac (-27809357428276391216902235672479336567026972695) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-27809357428276391216902235672479336567026972695 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144493996593761454163646482789204663589968132945759 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G027082E0AtanDown ^ 2)) * q11EdgeS004G027082E0AtanH4)) = N3.frac (144493996593761454163646482789204663589968132945759) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144493996593761454163646482789204663589968132945759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144493996593761454163646482789204663589968132945759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G027082E0AtanDown ^ 2)) * q11EdgeS004G027082E0AtanH4)) = q11EdgeS004G027082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082E0AtanDown ^ 2) 3 2 q11EdgeS004G027082E0AtanH4 q11EdgeS004G027082E0AtanH3 q11EdgeS004G027082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5ff1fe5b44bfc7aa : q11EdgeS004G027082E0AtanH2 = N3.frac (1222912031701057016641501681007527339011442370845408026678001015563211110613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G027082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082E0AtanH2_exact : hsum (-q11EdgeS004G027082E0AtanDown ^ 2) 2 4 = q11EdgeS004G027082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G027082E0AtanDown = N3.frac (-45762241753) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45762241753 : Int) * (-45762241753 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2094182770260016513009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082E0AtanDown * q11EdgeS004G027082E0AtanDown) = N3.frac (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082E0AtanDown ^ 2) = (q11EdgeS004G027082E0AtanDown * q11EdgeS004G027082E0AtanDown) := pow_two q11EdgeS004G027082E0AtanDown
  have hBridge8 : (q11EdgeS004G027082E0AtanDown ^ 2) = N3.frac (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082E0AtanDown ^ 2)) = N3.frac (-2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082E0AtanH2 = N3.frac (1222912031701057016641501681007527339011442370845408026678001015563211110613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5ff1fe5b44bfc7aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082E0AtanH3 = N3.frac (144493996593761454163646482789204663589968132945759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7534a8161ea46dee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2094182770260016513009 : Int) * (144493996593761454163646482789204663589968132945759 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-302596838072664751944697401463038491400793937879182260054416386514878831 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082E0AtanDown ^ 2)) * q11EdgeS004G027082E0AtanH3) = N3.frac (-302596838072664751944697401463038491400793937879182260054416386514878831) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-302596838072664751944697401463038491400793937879182260054416386514878831 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222912031701057016641501681007527339011442370845408026678001015563211110613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G027082E0AtanDown ^ 2)) * q11EdgeS004G027082E0AtanH3)) = N3.frac (1222912031701057016641501681007527339011442370845408026678001015563211110613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222912031701057016641501681007527339011442370845408026678001015563211110613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222912031701057016641501681007527339011442370845408026678001015563211110613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G027082E0AtanDown ^ 2)) * q11EdgeS004G027082E0AtanH3)) = q11EdgeS004G027082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082E0AtanDown ^ 2) 2 3 q11EdgeS004G027082E0AtanH3 q11EdgeS004G027082E0AtanH2 q11EdgeS004G027082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_abf7a8fadc5781f7 : q11EdgeS004G027082E0AtanH1 = N3.frac (2464504025182319120449012174026374076621133022775490553607325508131332171252804219645306691959280763) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G027082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082E0AtanH1_exact : hsum (-q11EdgeS004G027082E0AtanDown ^ 2) 1 5 = q11EdgeS004G027082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G027082E0AtanDown = N3.frac (-45762241753) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45762241753 : Int) * (-45762241753 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2094182770260016513009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082E0AtanDown * q11EdgeS004G027082E0AtanDown) = N3.frac (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082E0AtanDown ^ 2) = (q11EdgeS004G027082E0AtanDown * q11EdgeS004G027082E0AtanDown) := pow_two q11EdgeS004G027082E0AtanDown
  have hBridge8 : (q11EdgeS004G027082E0AtanDown ^ 2) = N3.frac (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082E0AtanDown ^ 2)) = N3.frac (-2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082E0AtanH1 = N3.frac (2464504025182319120449012174026374076621133022775490553607325508131332171252804219645306691959280763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_abf7a8fadc5781f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082E0AtanH2 = N3.frac (1222912031701057016641501681007527339011442370845408026678001015563211110613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5ff1fe5b44bfc7aa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2094182770260016513009 : Int) * (1222912031701057016641501681007527339011442370845408026678001015563211110613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2561001306332024717237896599458615744990700546443395681507548903331612023835615631214518452464517 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082E0AtanDown ^ 2)) * q11EdgeS004G027082E0AtanH2) = N3.frac (-2561001306332024717237896599458615744990700546443395681507548903331612023835615631214518452464517) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2561001306332024717237896599458615744990700546443395681507548903331612023835615631214518452464517 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464504025182319120449012174026374076621133022775490553607325508131332171252804219645306691959280763 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G027082E0AtanDown ^ 2)) * q11EdgeS004G027082E0AtanH2)) = N3.frac (2464504025182319120449012174026374076621133022775490553607325508131332171252804219645306691959280763) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464504025182319120449012174026374076621133022775490553607325508131332171252804219645306691959280763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464504025182319120449012174026374076621133022775490553607325508131332171252804219645306691959280763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G027082E0AtanDown ^ 2)) * q11EdgeS004G027082E0AtanH2)) = q11EdgeS004G027082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082E0AtanDown ^ 2) 1 4 q11EdgeS004G027082E0AtanH2 q11EdgeS004G027082E0AtanH1 q11EdgeS004G027082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_aecc68bcd06db538 : q11EdgeS004G027082E0AtanH0 = N3.frac (8942334705704364992604149503688890850423727007492082162865191625155615483793307699413969597345805628629101812293359191601973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G027082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082E0AtanH0_exact : hsum (-q11EdgeS004G027082E0AtanDown ^ 2) 0 6 = q11EdgeS004G027082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G027082E0AtanDown = N3.frac (-45762241753) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45762241753 : Int) * (-45762241753 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2094182770260016513009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082E0AtanDown * q11EdgeS004G027082E0AtanDown) = N3.frac (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082E0AtanDown ^ 2) = (q11EdgeS004G027082E0AtanDown * q11EdgeS004G027082E0AtanDown) := pow_two q11EdgeS004G027082E0AtanDown
  have hBridge8 : (q11EdgeS004G027082E0AtanDown ^ 2) = N3.frac (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082E0AtanDown ^ 2)) = N3.frac (-2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082E0AtanH0 = N3.frac (8942334705704364992604149503688890850423727007492082162865191625155615483793307699413969597345805628629101812293359191601973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aecc68bcd06db538
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082E0AtanH1 = N3.frac (2464504025182319120449012174026374076621133022775490553607325508131332171252804219645306691959280763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_abf7a8fadc5781f7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2094182770260016513009 : Int) * (2464504025182319120449012174026374076621133022775490553607325508131332171252804219645306691959280763 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-5161121866773270553610427301545294128703564661177309093043045257728526495047039977751551769871957296302678592210872945867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082E0AtanDown ^ 2)) * q11EdgeS004G027082E0AtanH1) = N3.frac (-5161121866773270553610427301545294128703564661177309093043045257728526495047039977751551769871957296302678592210872945867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-5161121866773270553610427301545294128703564661177309093043045257728526495047039977751551769871957296302678592210872945867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942334705704364992604149503688890850423727007492082162865191625155615483793307699413969597345805628629101812293359191601973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G027082E0AtanDown ^ 2)) * q11EdgeS004G027082E0AtanH1)) = N3.frac (8942334705704364992604149503688890850423727007492082162865191625155615483793307699413969597345805628629101812293359191601973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942334705704364992604149503688890850423727007492082162865191625155615483793307699413969597345805628629101812293359191601973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942334705704364992604149503688890850423727007492082162865191625155615483793307699413969597345805628629101812293359191601973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G027082E0AtanDown ^ 2)) * q11EdgeS004G027082E0AtanH1)) = q11EdgeS004G027082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082E0AtanDown ^ 2) 0 5 q11EdgeS004G027082E0AtanH1 q11EdgeS004G027082E0AtanH0 q11EdgeS004G027082E0AtanH1_exact hBridge33
theorem q11EdgeS004G027082E0AtanP0_exact : (q11EdgeS004G027082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G027082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G027082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G027082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f25dcb17941613f6 : q11EdgeS004G027082E0AtanP1 = N3.frac (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G027082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082E0AtanP1_exact : (q11EdgeS004G027082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G027082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G027082E0AtanP1 = N3.frac (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f25dcb17941613f6
  have hBridge2 : q11EdgeS004G027082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G027082E0AtanDown = N3.frac (-45762241753) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45762241753 : Int) * (-45762241753 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2094182770260016513009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082E0AtanDown * q11EdgeS004G027082E0AtanDown) = N3.frac (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082E0AtanDown ^ 2) = (q11EdgeS004G027082E0AtanDown * q11EdgeS004G027082E0AtanDown) := pow_two q11EdgeS004G027082E0AtanDown
  have hBridge10 : (q11EdgeS004G027082E0AtanDown ^ 2) = N3.frac (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2094182770260016513009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2094182770260016513009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082E0AtanP0 * (q11EdgeS004G027082E0AtanDown ^ 2)) = N3.frac (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2094182770260016513009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2094182770260016513009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082E0AtanP0 * (q11EdgeS004G027082E0AtanDown ^ 2)) = q11EdgeS004G027082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082E0AtanDown ^ 2) 0 q11EdgeS004G027082E0AtanP0 q11EdgeS004G027082E0AtanP1 q11EdgeS004G027082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6acda4f5c46fc351 : q11EdgeS004G027082E0AtanP2 = N3.frac (4385601475253917102985465896897359466234081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G027082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082E0AtanP2_exact : (q11EdgeS004G027082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G027082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G027082E0AtanP2 = N3.frac (4385601475253917102985465896897359466234081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6acda4f5c46fc351
  have hBridge2 : q11EdgeS004G027082E0AtanP1 = N3.frac (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f25dcb17941613f6
  have hBridge3 : q11EdgeS004G027082E0AtanDown = N3.frac (-45762241753) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45762241753 : Int) * (-45762241753 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2094182770260016513009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082E0AtanDown * q11EdgeS004G027082E0AtanDown) = N3.frac (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082E0AtanDown ^ 2) = (q11EdgeS004G027082E0AtanDown * q11EdgeS004G027082E0AtanDown) := pow_two q11EdgeS004G027082E0AtanDown
  have hBridge10 : (q11EdgeS004G027082E0AtanDown ^ 2) = N3.frac (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2094182770260016513009 : Int) * (2094182770260016513009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4385601475253917102985465896897359466234081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082E0AtanP1 * (q11EdgeS004G027082E0AtanDown ^ 2)) = N3.frac (4385601475253917102985465896897359466234081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4385601475253917102985465896897359466234081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4385601475253917102985465896897359466234081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082E0AtanP1 * (q11EdgeS004G027082E0AtanDown ^ 2)) = q11EdgeS004G027082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082E0AtanDown ^ 2) 1 q11EdgeS004G027082E0AtanP1 q11EdgeS004G027082E0AtanP2 q11EdgeS004G027082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0676d6a42d230f96 : q11EdgeS004G027082E0AtanP3 = N3.frac (9184251046703663375123127969691674638802347337374173218575659729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G027082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082E0AtanP3_exact : (q11EdgeS004G027082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G027082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G027082E0AtanP3 = N3.frac (9184251046703663375123127969691674638802347337374173218575659729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0676d6a42d230f96
  have hBridge2 : q11EdgeS004G027082E0AtanP2 = N3.frac (4385601475253917102985465896897359466234081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6acda4f5c46fc351
  have hBridge3 : q11EdgeS004G027082E0AtanDown = N3.frac (-45762241753) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45762241753 : Int) * (-45762241753 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2094182770260016513009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082E0AtanDown * q11EdgeS004G027082E0AtanDown) = N3.frac (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082E0AtanDown ^ 2) = (q11EdgeS004G027082E0AtanDown * q11EdgeS004G027082E0AtanDown) := pow_two q11EdgeS004G027082E0AtanDown
  have hBridge10 : (q11EdgeS004G027082E0AtanDown ^ 2) = N3.frac (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4385601475253917102985465896897359466234081 : Int) * (2094182770260016513009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (9184251046703663375123127969691674638802347337374173218575659729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082E0AtanP2 * (q11EdgeS004G027082E0AtanDown ^ 2)) = N3.frac (9184251046703663375123127969691674638802347337374173218575659729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9184251046703663375123127969691674638802347337374173218575659729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (9184251046703663375123127969691674638802347337374173218575659729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082E0AtanP2 * (q11EdgeS004G027082E0AtanDown ^ 2)) = q11EdgeS004G027082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082E0AtanDown ^ 2) 2 q11EdgeS004G027082E0AtanP2 q11EdgeS004G027082E0AtanP3 q11EdgeS004G027082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_565d81ef38b6e6d0 : q11EdgeS004G027082E0AtanP4 = N3.frac (19233500299749334067826046177179046891733956305923516519964678768443066758376285914561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G027082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082E0AtanP4_exact : (q11EdgeS004G027082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G027082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G027082E0AtanP4 = N3.frac (19233500299749334067826046177179046891733956305923516519964678768443066758376285914561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_565d81ef38b6e6d0
  have hBridge2 : q11EdgeS004G027082E0AtanP3 = N3.frac (9184251046703663375123127969691674638802347337374173218575659729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0676d6a42d230f96
  have hBridge3 : q11EdgeS004G027082E0AtanDown = N3.frac (-45762241753) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45762241753 : Int) * (-45762241753 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2094182770260016513009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082E0AtanDown * q11EdgeS004G027082E0AtanDown) = N3.frac (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082E0AtanDown ^ 2) = (q11EdgeS004G027082E0AtanDown * q11EdgeS004G027082E0AtanDown) := pow_two q11EdgeS004G027082E0AtanDown
  have hBridge10 : (q11EdgeS004G027082E0AtanDown ^ 2) = N3.frac (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9184251046703663375123127969691674638802347337374173218575659729 : Int) * (2094182770260016513009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (19233500299749334067826046177179046891733956305923516519964678768443066758376285914561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082E0AtanP3 * (q11EdgeS004G027082E0AtanDown ^ 2)) = N3.frac (19233500299749334067826046177179046891733956305923516519964678768443066758376285914561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19233500299749334067826046177179046891733956305923516519964678768443066758376285914561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (19233500299749334067826046177179046891733956305923516519964678768443066758376285914561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082E0AtanP3 * (q11EdgeS004G027082E0AtanDown ^ 2)) = q11EdgeS004G027082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082E0AtanDown ^ 2) 3 q11EdgeS004G027082E0AtanP3 q11EdgeS004G027082E0AtanP4 q11EdgeS004G027082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9aef13204183f82b : q11EdgeS004G027082E0AtanP5 = N3.frac (40278464939525918404713695382558705229868817084844640498306590902430712436566753905322541320190553719024049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G027082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082E0AtanP5_exact : (q11EdgeS004G027082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G027082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G027082E0AtanP5 = N3.frac (40278464939525918404713695382558705229868817084844640498306590902430712436566753905322541320190553719024049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9aef13204183f82b
  have hBridge2 : q11EdgeS004G027082E0AtanP4 = N3.frac (19233500299749334067826046177179046891733956305923516519964678768443066758376285914561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_565d81ef38b6e6d0
  have hBridge3 : q11EdgeS004G027082E0AtanDown = N3.frac (-45762241753) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45762241753 : Int) * (-45762241753 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2094182770260016513009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082E0AtanDown * q11EdgeS004G027082E0AtanDown) = N3.frac (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082E0AtanDown ^ 2) = (q11EdgeS004G027082E0AtanDown * q11EdgeS004G027082E0AtanDown) := pow_two q11EdgeS004G027082E0AtanDown
  have hBridge10 : (q11EdgeS004G027082E0AtanDown ^ 2) = N3.frac (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19233500299749334067826046177179046891733956305923516519964678768443066758376285914561 : Int) * (2094182770260016513009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (40278464939525918404713695382558705229868817084844640498306590902430712436566753905322541320190553719024049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082E0AtanP4 * (q11EdgeS004G027082E0AtanDown ^ 2)) = N3.frac (40278464939525918404713695382558705229868817084844640498306590902430712436566753905322541320190553719024049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40278464939525918404713695382558705229868817084844640498306590902430712436566753905322541320190553719024049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (40278464939525918404713695382558705229868817084844640498306590902430712436566753905322541320190553719024049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082E0AtanP4 * (q11EdgeS004G027082E0AtanDown ^ 2)) = q11EdgeS004G027082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082E0AtanDown ^ 2) 4 q11EdgeS004G027082E0AtanP4 q11EdgeS004G027082E0AtanP5 q11EdgeS004G027082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_92f954fd6e502f3a : q11EdgeS004G027082E0AtanP6 = N3.frac (84350467288877336294508099014354910108259704909471655871302824768181013039335130373340374779476310834661851776877259967592353441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G027082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082E0AtanP6_exact : (q11EdgeS004G027082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G027082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G027082E0AtanP6 = N3.frac (84350467288877336294508099014354910108259704909471655871302824768181013039335130373340374779476310834661851776877259967592353441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_92f954fd6e502f3a
  have hBridge2 : q11EdgeS004G027082E0AtanP5 = N3.frac (40278464939525918404713695382558705229868817084844640498306590902430712436566753905322541320190553719024049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9aef13204183f82b
  have hBridge3 : q11EdgeS004G027082E0AtanDown = N3.frac (-45762241753) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45762241753 : Int) * (-45762241753 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2094182770260016513009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082E0AtanDown * q11EdgeS004G027082E0AtanDown) = N3.frac (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082E0AtanDown ^ 2) = (q11EdgeS004G027082E0AtanDown * q11EdgeS004G027082E0AtanDown) := pow_two q11EdgeS004G027082E0AtanDown
  have hBridge10 : (q11EdgeS004G027082E0AtanDown ^ 2) = N3.frac (2094182770260016513009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40278464939525918404713695382558705229868817084844640498306590902430712436566753905322541320190553719024049 : Int) * (2094182770260016513009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (84350467288877336294508099014354910108259704909471655871302824768181013039335130373340374779476310834661851776877259967592353441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082E0AtanP5 * (q11EdgeS004G027082E0AtanDown ^ 2)) = N3.frac (84350467288877336294508099014354910108259704909471655871302824768181013039335130373340374779476310834661851776877259967592353441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84350467288877336294508099014354910108259704909471655871302824768181013039335130373340374779476310834661851776877259967592353441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (84350467288877336294508099014354910108259704909471655871302824768181013039335130373340374779476310834661851776877259967592353441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082E0AtanP5 * (q11EdgeS004G027082E0AtanDown ^ 2)) = q11EdgeS004G027082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082E0AtanDown ^ 2) 5 q11EdgeS004G027082E0AtanP5 q11EdgeS004G027082E0AtanP6 q11EdgeS004G027082E0AtanP5_exact hBridge19
def q11EdgeS004G027082E0AtanSeries : QI := ⟨((-6431336268730391173937758980061545197851934987097065053892946106343375324791447310866545795791256414622227014266364050120282586222477982386220871002052217159617 : Rat) / (45045 * 2 ^ 520)), ((-6431336268589771983738514430957747710935213236006822483499427834895442133842515106646270247093375451912844657104317981882002534864791711028579081188074861215807 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G027082E0AtanShifted : QI := ⟨((6223138405858363943604106447102074076488541725889903293730556994951676466510407973863724501572178326675199169140996351242964987486639645469098565958831430115111290063509288463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1244627681174354886925507586921103161096628053655717193801834000461195026636279955358525653355625901829930289201369048661464476675394199902664906478446526159246598423929782781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G027082E0AtanPositive : QI := ⟨((3387646914517744499069086138651976530289258509130668117775722464873328404200660375163195536184351568467405075998201570220581366416552219178755847917276462669450385522499419651 : Rat) / (859165191650390625 * 2 ^ 520)), ((16938234572602132986442587120729665235708263152988822866063024652202945614395431108582826619557233307473836107511266919546695073316355421637310301680338217793417221431268444657 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G027082E0AtanValue : QI := ⟨((1263058733927 : Rat) / 1099511627776), ((1263058733929 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bae40d8544c4ac68 : q11EdgeS004G027082E0AtanSeries.lo = N3.frac (-6431336268730391173937758980061545197851934987097065053892946106343375324791447310866545795791256414622227014266364050120282586222477982386220871002052217159617) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ee60ad2bb06ddc1d : q11EdgeS004G027082E0AtanSeries.hi = N3.frac (-6431336268589771983738514430957747710935213236006822483499427834895442133842515106646270247093375451912844657104317981882002534864791711028579081188074861215807) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082E0AtanSeries_exact : atser q11EdgeS004G027082E0AtanRatio = q11EdgeS004G027082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G027082E0AtanRatio q11EdgeS004G027082E0AtanDown q11EdgeS004G027082E0AtanUp q11EdgeS004G027082E0AtanH0 q11EdgeS004G027082E0AtanP6 q11EdgeS004G027082E0AtanSeries
    q11EdgeS004G027082E0AtanDown_exact q11EdgeS004G027082E0AtanUp_exact q11EdgeS004G027082E0AtanH0_exact q11EdgeS004G027082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082E0AtanDown = N3.frac (-45762241753) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G027082E0AtanUp = N3.frac (-5720280219) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G027082E0AtanH0 = N3.frac (8942334705704364992604149503688890850423727007492082162865191625155615483793307699413969597345805628629101812293359191601973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aecc68bcd06db538
  have hBridge7 : q11EdgeS004G027082E0AtanP6 = N3.frac (84350467288877336294508099014354910108259704909471655871302824768181013039335130373340374779476310834661851776877259967592353441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_92f954fd6e502f3a
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-45762241753 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45762241752 rfl
  have hBridge11 : q11EdgeS004G027082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-45762241753 : Int) * (8942334705704364992604149503688890850423727007492082162865191625155615483793307699413969597345805628629101812293359191601973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-409221282638685258938901146618765988397520357804127906170376018299042232014859400424098333139130824317873095105419130682554135777778669 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G027082E0AtanDown * q11EdgeS004G027082E0AtanH0) = N3.frac (-409221282638685258938901146618765988397520357804127906170376018299042232014859400424098333139130824317873095105419130682554135777778669) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G027082E0AtanDown) = N3.frac (45762241753) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-45762241753) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (45762241753 : Int) * (84350467288877336294508099014354910108259704909471655871302824768181013039335130373340374779476310834661851776877259967592353441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3860066476052123151471960833311370413716764018175682895483781722113295700770499534530575376814018999152368873020109786045190223521263422073 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G027082E0AtanDown) * q11EdgeS004G027082E0AtanP6) = N3.frac (3860066476052123151471960833311370413716764018175682895483781722113295700770499534530575376814018999152368873020109786045190223521263422073) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3860066476052123151471960833311370413716764018175682895483781722113295700770499534530575376814018999152368873020109786045190223521263422073 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3860066476052123151471960833311370413716764018175682895483781722113295700770499534530575376814018999152368873020109786045190223521263422073 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G027082E0AtanDown) * q11EdgeS004G027082E0AtanP6) / (13 : Rat)) = N3.frac (3860066476052123151471960833311370413716764018175682895483781722113295700770499534530575376814018999152368873020109786045190223521263422073) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-409221282638685258938901146618765988397520357804127906170376018299042232014859400424098333139130824317873095105419130682554135777778669 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3860066476052123151471960833311370413716764018175682895483781722113295700770499534530575376814018999152368873020109786045190223521263422073 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-6431336268730391173937758980061545197851934987097065053892946106343375324791447310866545795791256414622227014266364050120282586222477982386220871002052217159617 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G027082E0AtanDown * q11EdgeS004G027082E0AtanH0) - (((-q11EdgeS004G027082E0AtanDown) * q11EdgeS004G027082E0AtanP6) / (13 : Rat))) = N3.frac (-6431336268730391173937758980061545197851934987097065053892946106343375324791447310866545795791256414622227014266364050120282586222477982386220871002052217159617) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-409221282638685258938901146618765988397520357804127906170376018299042232014859400424098333139130824317873095105419130682554135777778669 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3860066476052123151471960833311370413716764018175682895483781722113295700770499534530575376814018999152368873020109786045190223521263422073 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-6431336268730391147187498301020331758151246412249268086835771460385892859088839976621406589451694640325339652945212385994366296193117165093052621999696702193727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G027082E0AtanDown * q11EdgeS004G027082E0AtanH0) + (((-q11EdgeS004G027082E0AtanDown) * q11EdgeS004G027082E0AtanP6) / (13 : Rat))) = N3.frac (-6431336268730391147187498301020331758151246412249268086835771460385892859088839976621406589451694640325339652945212385994366296193117165093052621999696702193727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-5720280219 : Int) * 1099511627776 - (-45762241753 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G027082E0AtanUp - q11EdgeS004G027082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-6431336268730391147187498301020331758151246412249268086835771460385892859088839976621406589451694640325339652945212385994366296193117165093052621999696702193727 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-6431336268589771983738514430957747710935213236006822483499427834895442133842515106646270247093375451912844657104317981882002534864791711028579081188074861215807 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G027082E0AtanDown * q11EdgeS004G027082E0AtanH0) + (((-q11EdgeS004G027082E0AtanDown) * q11EdgeS004G027082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G027082E0AtanUp - q11EdgeS004G027082E0AtanDown)) = N3.frac (-6431336268589771983738514430957747710935213236006822483499427834895442133842515106646270247093375451912844657104317981882002534864791711028579081188074861215807) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G027082E0AtanSeries.lo = N3.frac (-6431336268730391173937758980061545197851934987097065053892946106343375324791447310866545795791256414622227014266364050120282586222477982386220871002052217159617) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bae40d8544c4ac68
  have hBridge53 : q11EdgeS004G027082E0AtanSeries.hi = N3.frac (-6431336268589771983738514430957747710935213236006822483499427834895442133842515106646270247093375451912844657104317981882002534864791711028579081188074861215807) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee60ad2bb06ddc1d
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-6431336268730391173937758980061545197851934987097065053892946106343375324791447310866545795791256414622227014266364050120282586222477982386220871002052217159617 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-6431336268730391173937758980061545197851934987097065053892946106343375324791447310866545795791256414622227014266364050120282586222477982386220871002052217159617 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G027082E0AtanDown * q11EdgeS004G027082E0AtanH0) - (((-q11EdgeS004G027082E0AtanDown) * q11EdgeS004G027082E0AtanP6) / (13 : Rat))) = q11EdgeS004G027082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-6431336268589771983738514430957747710935213236006822483499427834895442133842515106646270247093375451912844657104317981882002534864791711028579081188074861215807 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-6431336268589771983738514430957747710935213236006822483499427834895442133842515106646270247093375451912844657104317981882002534864791711028579081188074861215807 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G027082E0AtanDown * q11EdgeS004G027082E0AtanH0) + (((-q11EdgeS004G027082E0AtanDown) * q11EdgeS004G027082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G027082E0AtanUp - q11EdgeS004G027082E0AtanDown)) = q11EdgeS004G027082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_de59317558d84543 : q11EdgeS004G027082E0AtanShifted.lo = N3.frac (6223138405858363943604106447102074076488541725889903293730556994951676466510407973863724501572178326675199169140996351242964987486639645469098565958831430115111290063509288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2c6dcd7c2b507c38 : q11EdgeS004G027082E0AtanShifted.hi = N3.frac (1244627681174354886925507586921103161096628053655717193801834000461195026636279955358525653355625901829930289201369048661464476675394199902664906478446526159246598423929782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082E0AtanShifted_exact : atanS q11EdgeS004G027082E0AtanReduced = q11EdgeS004G027082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G027082E0AtanReduced q11EdgeS004G027082E0AtanRatio q11EdgeS004G027082E0AtanIndex q11EdgeS004G027082E0AtanSeries q11EdgeS004G027082E0AtanShifted
    q11EdgeS004G027082E0AtanIndex_exact q11EdgeS004G027082E0AtanRatio_exact q11EdgeS004G027082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G027082E0AtanSeries.lo = N3.frac (-6431336268730391173937758980061545197851934987097065053892946106343375324791447310866545795791256414622227014266364050120282586222477982386220871002052217159617) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bae40d8544c4ac68
  have hBridge9 : q11EdgeS004G027082E0AtanSeries.hi = N3.frac (-6431336268589771983738514430957747710935213236006822483499427834895442133842515106646270247093375451912844657104317981882002534864791711028579081188074861215807) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee60ad2bb06ddc1d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-6431336268730391173937758980061545197851934987097065053892946106343375324791447310866545795791256414622227014266364050120282586222477982386220871002052217159617 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6223138405858363943604106447102074076488541725889903293730556994951676466510407973863724501572178326675199169140996351242964987486639645469098565958831430115111290063509288463 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G027082E0AtanSeries.lo) = N3.frac (6223138405858363943604106447102074076488541725889903293730556994951676466510407973863724501572178326675199169140996351242964987486639645469098565958831430115111290063509288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-6431336268589771983738514430957747710935213236006822483499427834895442133842515106646270247093375451912844657104317981882002534864791711028579081188074861215807 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1244627681174354886925507586921103161096628053655717193801834000461195026636279955358525653355625901829930289201369048661464476675394199902664906478446526159246598423929782781 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G027082E0AtanSeries.hi) = N3.frac (1244627681174354886925507586921103161096628053655717193801834000461195026636279955358525653355625901829930289201369048661464476675394199902664906478446526159246598423929782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G027082E0AtanShifted.lo = N3.frac (6223138405858363943604106447102074076488541725889903293730556994951676466510407973863724501572178326675199169140996351242964987486639645469098565958831430115111290063509288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de59317558d84543
  have hBridge21 : q11EdgeS004G027082E0AtanShifted.hi = N3.frac (1244627681174354886925507586921103161096628053655717193801834000461195026636279955358525653355625901829930289201369048661464476675394199902664906478446526159246598423929782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c6dcd7c2b507c38
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6223138405858363943604106447102074076488541725889903293730556994951676466510407973863724501572178326675199169140996351242964987486639645469098565958831430115111290063509288463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6223138405858363943604106447102074076488541725889903293730556994951676466510407973863724501572178326675199169140996351242964987486639645469098565958831430115111290063509288463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G027082E0AtanSeries.lo) = q11EdgeS004G027082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1244627681174354886925507586921103161096628053655717193801834000461195026636279955358525653355625901829930289201369048661464476675394199902664906478446526159246598423929782781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1244627681174354886925507586921103161096628053655717193801834000461195026636279955358525653355625901829930289201369048661464476675394199902664906478446526159246598423929782781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G027082E0AtanSeries.hi) = q11EdgeS004G027082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G027082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_50b98885463b7045 : q11EdgeS004G027082E0AtanPositive.lo = N3.frac (3387646914517744499069086138651976530289258509130668117775722464873328404200660375163195536184351568467405075998201570220581366416552219178755847917276462669450385522499419651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_36d69f80f997a82e : q11EdgeS004G027082E0AtanPositive.hi = N3.frac (16938234572602132986442587120729665235708263152988822866063024652202945614395431108582826619557233307473836107511266919546695073316355421637310301680338217793417221431268444657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082E0AtanPositive_exact : atanP q11EdgeS004G027082E0AtanMagnitude = q11EdgeS004G027082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G027082E0AtanMagnitude q11EdgeS004G027082E0AtanReduced q11EdgeS004G027082E0AtanShifted q11EdgeS004G027082E0AtanPositive
    q11EdgeS004G027082E0AtanReduced_exact q11EdgeS004G027082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082E0AtanMagnitude = N3.frac (11869281068889269412601) (5329722035150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt7 : (1 : Int) * 5329722035150000000000 < (11869281068889269412601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6539559033739269412600 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G027082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G027082E0AtanShifted.lo = N3.frac (6223138405858363943604106447102074076488541725889903293730556994951676466510407973863724501572178326675199169140996351242964987486639645469098565958831430115111290063509288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de59317558d84543
  have hBridge24 : q11EdgeS004G027082E0AtanShifted.hi = N3.frac (1244627681174354886925507586921103161096628053655717193801834000461195026636279955358525653355625901829930289201369048661464476675394199902664906478446526159246598423929782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c6dcd7c2b507c38
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1244627681174354886925507586921103161096628053655717193801834000461195026636279955358525653355625901829930289201369048661464476675394199902664906478446526159246598423929782781 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3387646914517744499069086138651976530289258509130668117775722464873328404200660375163195536184351568467405075998201570220581366416552219178755847917276462669450385522499419651 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G027082E0AtanShifted.hi) = N3.frac (3387646914517744499069086138651976530289258509130668117775722464873328404200660375163195536184351568467405075998201570220581366416552219178755847917276462669450385522499419651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (6223138405858363943604106447102074076488541725889903293730556994951676466510407973863724501572178326675199169140996351242964987486639645469098565958831430115111290063509288463 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (16938234572602132986442587120729665235708263152988822866063024652202945614395431108582826619557233307473836107511266919546695073316355421637310301680338217793417221431268444657 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G027082E0AtanShifted.lo) = N3.frac (16938234572602132986442587120729665235708263152988822866063024652202945614395431108582826619557233307473836107511266919546695073316355421637310301680338217793417221431268444657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G027082E0AtanPositive.lo = N3.frac (3387646914517744499069086138651976530289258509130668117775722464873328404200660375163195536184351568467405075998201570220581366416552219178755847917276462669450385522499419651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50b98885463b7045
  have hBridge46 : q11EdgeS004G027082E0AtanPositive.hi = N3.frac (16938234572602132986442587120729665235708263152988822866063024652202945614395431108582826619557233307473836107511266919546695073316355421637310301680338217793417221431268444657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_36d69f80f997a82e
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3387646914517744499069086138651976530289258509130668117775722464873328404200660375163195536184351568467405075998201570220581366416552219178755847917276462669450385522499419651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3387646914517744499069086138651976530289258509130668117775722464873328404200660375163195536184351568467405075998201570220581366416552219178755847917276462669450385522499419651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G027082E0AtanShifted.hi) = q11EdgeS004G027082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (16938234572602132986442587120729665235708263152988822866063024652202945614395431108582826619557233307473836107511266919546695073316355421637310301680338217793417221431268444657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (16938234572602132986442587120729665235708263152988822866063024652202945614395431108582826619557233307473836107511266919546695073316355421637310301680338217793417221431268444657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G027082E0AtanShifted.lo) = q11EdgeS004G027082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G027082E0AtanValue_exact : atanI q11EdgeS004G027082E0AtanArgument = q11EdgeS004G027082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G027082E0AtanArgument q11EdgeS004G027082E0AtanMagnitude q11EdgeS004G027082E0AtanPositive q11EdgeS004G027082E0AtanValue
    q11EdgeS004G027082E0AtanMagnitude_exact q11EdgeS004G027082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082E0AtanArgument = N3.frac (11869281068889269412601) (5329722035150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt7 : (0 : Int) * 5329722035150000000000 ≤ (11869281068889269412601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11869281068889269412601 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G027082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082E0AtanPositive.lo = N3.frac (3387646914517744499069086138651976530289258509130668117775722464873328404200660375163195536184351568467405075998201570220581366416552219178755847917276462669450385522499419651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50b98885463b7045
  have hBridge10 : q11EdgeS004G027082E0AtanPositive.hi = N3.frac (16938234572602132986442587120729665235708263152988822866063024652202945614395431108582826619557233307473836107511266919546695073316355421637310301680338217793417221431268444657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_36d69f80f997a82e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1263058733927 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3387646914517744499069086138651976530289258509130668117775722464873328404200660375163195536184351568467405075998201570220581366416552219178755847917276462669450385522499419651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2526674249868240023900273429030949624797375618960547027851353944269324372974305499488621194707897345024686380033550736923794898919004595033031450028731216314081172486331826176 rfl
  have hInt13 : (3387646914517744499069086138651976530289258509130668117775722464873328404200660375163195536184351568467405075998201570220581366416552219178755847917276462669450385522499419651 : Int) * 1099511627776 < ((1263058733927 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 422323348785394186794609168841034451434597200319650040994143249248482564206665807005716831468509710152547433696968131048408927503183555568712220476537622085918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G027082E0AtanPositive.lo) = N3.frac (1263058733927) 1099511627776 := root129_rdn_cert (1263058733927 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1263058733929 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (16938234572602132986442587120729665235708263152988822866063024652202945614395431108582826619557233307473836107511266919546695073316355421637310301680338217793417221431268444657 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12633374151583048798228484430490009827730458707434174508284803791255637364998743774360980814942953002256111193370163619355414715991101807100026446386829857405000089241839992831 rfl
  have hInt17 : (16938234572602132986442587120729665235708263152988822866063024652202945614395431108582826619557233307473836107511266919546695073316355421637310301680338217793417221431268444657 : Int) * 1099511627776 ≤ (1263058733929 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2111613841685122255245928558869910553429405388966810835942682176333397320906112758110709315939082273630057875282430720505604416119838945908691906139514334594999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G027082E0AtanPositive.hi) = N3.frac (1263058733929) 1099511627776 := root129_rup_cert (1263058733929 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G027082E0AtanValue.lo = N3.frac (1263058733927) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G027082E0AtanValue.hi = N3.frac (1263058733929) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1263058733927 : Int) * 1099511627776 = (1263058733927 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G027082E0AtanPositive.lo) = q11EdgeS004G027082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1263058733929 : Int) * 1099511627776 = (1263058733929 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G027082E0AtanPositive.hi) = q11EdgeS004G027082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G027082E0 : EV := ⟨⟨((592234698457 : Rat) / 1099511627776), ((148058674615 : Rat) / 274877906944)⟩, ⟨((104486431571 : Rat) / 137438953472), ((1671782905137 : Rat) / 2199023255552)⟩, ⟨((1263058733927 : Rat) / 1099511627776), ((1263058733929 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G027082E0AtU_exact : edge q11EdgeS004G027082E0U q11EdgeS004G027082Y = q11EdgeS004G027082E0 := by
  refine q11Edge082_exact q11EdgeS004G027082E0U q11EdgeS004G027082Y q11EdgeS004G027082E0LogArgument q11EdgeS004G027082E0AtanArgument q11EdgeS004G027082E0LogValue q11EdgeS004G027082E0AtanValue q11EdgeS004G027082E0
    q11EdgeS004G027082E0LogArgument_exact q11EdgeS004G027082E0AtanArgument_exact q11EdgeS004G027082E0LogValue_exact q11EdgeS004G027082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082E0U = N3.frac (11869281068889269412601) (6083348409525503245000) := rfl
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
  have hInt18 : (0 : Int) * 6083348409525503245000 ≤ (11869281068889269412601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11869281068889269412601 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G027082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1216669681905100649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1216669681905100648 rfl
  have hInt22 : (0 : Int) * 1216669681905100649 ≤ (1065944407030000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1065944407030000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G027082E0LogValue.lo = N3.frac (104486431571) (68719476736) := rfl
  have hBridge25 : q11EdgeS004G027082E0LogValue.hi = N3.frac (1671782905137) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (104486431571 : Int) * (137438953472 : Int) = (104486431571 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082E0LogValue.lo) = N3.frac (104486431571) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1671782905137 : Int) * (2199023255552 : Int) = (1671782905137 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082E0LogValue.hi) = N3.frac (1671782905137) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G027082E0AtanValue.lo = N3.frac (1263058733927) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G027082E0AtanValue.hi = N3.frac (1263058733929) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((104486431571 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-32952521901 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082E0LogValue.lo) - (1 : Rat)) = N3.frac (-32952521901) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (836089039010740842086940016640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11869281068889269412601 : Int) * (-32952521901 : Int) * (836089039010740842086940016640000 : Int) = (-391122744371698340062623857874501 : Int) * 6083348409525503245000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS004G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082E0LogValue.lo) - (1 : Rat))) = N3.frac (-391122744371698340062623857874501) (836089039010740842086940016640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10451112987634260526086750208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1065944407030000000 : Int) * (1263058733927 : Int) * (10451112987634260526086750208 : Int) = (10518362446717801236771953125 : Int) * 1216669681905100649 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G027082Y * q11EdgeS004G027082E0AtanValue.lo) = N3.frac (10518362446717801236771953125) (10451112987634260526086750208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (836089039010740842086940016640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10451112987634260526086750208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (49181708177102402475702353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-391122744371698340062623857874501 : Int) * 10451112987634260526086750208 + (10518362446717801236771953125 : Int) * 836089039010740842086940016640000) * (49181708177102402475702353920000 : Int) = (26490955962689750522301905419147 : Int) * 836089039010740842086940016640000 * 10451112987634260526086750208 := rfl
  have hBridge57 : ((q11EdgeS004G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082E0AtanValue.lo)) = N3.frac (26490955962689750522301905419147) (49181708177102402475702353920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1671782905137 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-527240350415 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082E0LogValue.hi) - (1 : Rat)) = N3.frac (-527240350415) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2675484924834370694678208053248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (11869281068889269412601 : Int) * (-527240350415 : Int) * (2675484924834370694678208053248000 : Int) = (-1251592781987060831986618491315883 : Int) * 6083348409525503245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082E0LogValue.hi) - (1 : Rat))) = N3.frac (-1251592781987060831986618491315883) (2675484924834370694678208053248000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10451112987634260526086750208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1065944407030000000 : Int) * (1263058733929 : Int) * (10451112987634260526086750208 : Int) = (10518362446734456618131796875 : Int) * 1216669681905100649 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G027082Y * q11EdgeS004G027082E0AtanValue.hi) = N3.frac (10518362446734456618131796875) (10451112987634260526086750208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2675484924834370694678208053248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10451112987634260526086750208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2675484924834370694678208053248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1251592781987060831986618491315883 : Int) * 10451112987634260526086750208 + (10518362446734456618131796875 : Int) * 2675484924834370694678208053248000) * (2675484924834370694678208053248000 : Int) = (1441108004376960062255121508684117 : Int) * 2675484924834370694678208053248000 * 10451112987634260526086750208 := rfl
  have hBridge77 : ((q11EdgeS004G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082E0AtanValue.hi)) = N3.frac (1441108004376960062255121508684117) (2675484924834370694678208053248000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (49181708177102402475702353920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (592234698457 : Int) * 49181708177102402475702353920000 ≤ (26490955962689750522301905419147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12928237839680374816421625987072 rfl
  have hInt80 : (26490955962689750522301905419147 : Int) * 1099511627776 < ((592234698457 : Int)+1) * 49181708177102402475702353920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36253470337422027659280727932927 rfl
  have hBridge81 : (rdn ((q11EdgeS004G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082E0AtanValue.lo))) = N3.frac (592234698457) 1099511627776 := root129_rdn_cert (592234698457 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2675484924834370694678208053248000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((592234698460 : Int)-1) * 2675484924834370694678208053248000 < (1441108004376960062255121508684117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2650481878896044952147706922401791 rfl
  have hInt84 : (1441108004376960062255121508684117 : Int) * 1099511627776 ≤ (592234698460 : Int) * 2675484924834370694678208053248000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25003045938325742530501130846208 rfl
  have hBridge85 : (rup ((q11EdgeS004G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082E0AtanValue.hi))) = N3.frac (592234698460) 1099511627776 := root129_rup_cert (592234698460 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G027082E0.g.lo = N3.frac (592234698457) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (592234698457 : Int) * 1099511627776 = (592234698457 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082E0AtanValue.lo))) = q11EdgeS004G027082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G027082E0.g.hi = N3.frac (148058674615) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (592234698460 : Int) * 274877906944 = (148058674615 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082E0AtanValue.hi))) = q11EdgeS004G027082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G027082E0.l.lo = N3.frac (104486431571) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (104486431571 : Int) * 137438953472 = (104486431571 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082E0LogValue.lo) = q11EdgeS004G027082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G027082E0.l.hi = N3.frac (1671782905137) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1671782905137 : Int) * 2199023255552 = (1671782905137 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082E0LogValue.hi) = q11EdgeS004G027082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G027082E0.a.lo = N3.frac (1263058733927) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1263058733927 : Int) * 1099511627776 = (1263058733927 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G027082E0AtanValue.lo = q11EdgeS004G027082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G027082E0.a.hi = N3.frac (1263058733929) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1263058733929 : Int) * 1099511627776 = (1263058733929 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G027082E0AtanValue.hi = q11EdgeS004G027082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G027082E0_exact : edge (q11EdgeS004G027082X) q11EdgeS004G027082Y = q11EdgeS004G027082E0 := by
  rw [q11EdgeS004G027082E0U_exact]
  exact q11EdgeS004G027082E0AtU_exact

end Li2Lean.P0.Q11Data
end
