/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G009.Coordinates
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
def q11EdgeS000G009082E0U : Rat := ((3007990031669836222889 : Rat) / 1250066367045031805000)
def q11EdgeS000G009082E0LogArgument : Rat := ((9048439074901166433904917604612202087506321 : Rat) / 1562665922017164178753632733461558025000000)
def q11EdgeS000G009082E0AtanArgument : Rat := ((3007990031669836222889 : Rat) / 20857715025000000000)
theorem q11EdgeS000G009082E0U_exact : q11EdgeS000G009082X = q11EdgeS000G009082E0U := by
  have hBridge1 : q11EdgeS000G009082X = N3.frac (3007990031669836222889) (1250066367045031805000) := rfl
  have hBridge2 : q11EdgeS000G009082E0U = N3.frac (3007990031669836222889) (1250066367045031805000) := rfl
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007990031669836222889 : Int) * 1250066367045031805000 = (3007990031669836222889 : Int) * 1250066367045031805000 := rfl
  have hBridge6 : q11EdgeS000G009082X = q11EdgeS000G009082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G009082E0LogArgument_exact : q11EdgeS000G009082E0U ^ 2 + q11EdgeS000G009082Y ^ 2 = q11EdgeS000G009082E0LogArgument := by
  have hBridge1 : q11EdgeS000G009082E0U = N3.frac (3007990031669836222889) (1250066367045031805000) := rfl
  have hInt2 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007990031669836222889 : Int) * (3007990031669836222889 : Int) * (1562665922017164178753632733461558025000000 : Int) = (9048004030625102323154292604612202087506321 : Int) * 1250066367045031805000 * 1250066367045031805000 := rfl
  have hBridge6 : (q11EdgeS000G009082E0U * q11EdgeS000G009082E0U) = N3.frac (9048004030625102323154292604612202087506321) (1562665922017164178753632733461558025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082E0U ^ 2) = (q11EdgeS000G009082E0U * q11EdgeS000G009082E0U) := pow_two q11EdgeS000G009082E0U
  have hBridge8 : (q11EdgeS000G009082E0U ^ 2) = N3.frac (9048004030625102323154292604612202087506321) (1562665922017164178753632733461558025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082Y = N3.frac (4171543005000000) (250013273409006361) := rfl
  have hInt10 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62506636880686567150145309338462321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4171543005000000 : Int) * (4171543005000000 : Int) * (62506636880686567150145309338462321 : Int) = (17401771042564430025000000000000 : Int) * 250013273409006361 * 250013273409006361 := rfl
  have hBridge14 : (q11EdgeS000G009082Y * q11EdgeS000G009082Y) = N3.frac (17401771042564430025000000000000) (62506636880686567150145309338462321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G009082Y ^ 2) = (q11EdgeS000G009082Y * q11EdgeS000G009082Y) := pow_two q11EdgeS000G009082Y
  have hBridge16 : (q11EdgeS000G009082Y ^ 2) = N3.frac (17401771042564430025000000000000) (62506636880686567150145309338462321) := hBridge15.trans hBridge14
  have hInt17 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62506636880686567150145309338462321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((9048004030625102323154292604612202087506321 : Int) * 62506636880686567150145309338462321 + (17401771042564430025000000000000 : Int) * 1562665922017164178753632733461558025000000) * (1562665922017164178753632733461558025000000 : Int) = (9048439074901166433904917604612202087506321 : Int) * 1562665922017164178753632733461558025000000 * 62506636880686567150145309338462321 := rfl
  have hBridge21 : ((q11EdgeS000G009082E0U ^ 2) + (q11EdgeS000G009082Y ^ 2)) = N3.frac (9048439074901166433904917604612202087506321) (1562665922017164178753632733461558025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G009082E0LogArgument = N3.frac (9048439074901166433904917604612202087506321) (1562665922017164178753632733461558025000000) := rfl
  have hInt23 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9048439074901166433904917604612202087506321 : Int) * 1562665922017164178753632733461558025000000 = (9048439074901166433904917604612202087506321 : Int) * 1562665922017164178753632733461558025000000 := rfl
  have hBridge26 : ((q11EdgeS000G009082E0U ^ 2) + (q11EdgeS000G009082Y ^ 2)) = q11EdgeS000G009082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G009082E0AtanArgument_exact : q11EdgeS000G009082E0U / q11EdgeS000G009082Y = q11EdgeS000G009082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G009082E0U = N3.frac (3007990031669836222889) (1250066367045031805000) := rfl
  have hBridge2 : q11EdgeS000G009082Y = N3.frac (4171543005000000) (250013273409006361) := rfl
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20857715025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4171543005000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3007990031669836222889 : Int) * 250013273409006361 * (20857715025000000000 : Int) = (3007990031669836222889 : Int) * 1250066367045031805000 * (4171543005000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G009082E0U / q11EdgeS000G009082Y) = N3.frac (3007990031669836222889) (20857715025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G009082E0AtanArgument = N3.frac (3007990031669836222889) (20857715025000000000) := rfl
  have hInt10 : (20857715025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (20857715025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3007990031669836222889 : Int) * 20857715025000000000 = (3007990031669836222889 : Int) * 20857715025000000000 := rfl
  have hBridge13 : (q11EdgeS000G009082E0U / q11EdgeS000G009082Y) = q11EdgeS000G009082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G009082E0LogK : Int := 3
def q11EdgeS000G009082E0LogDown : Rat := ((397912304699 : Rat) / 549755813888)
def q11EdgeS000G009082E0LogUp : Rat := ((795824609399 : Rat) / 1099511627776)
def q11EdgeS000G009082E0LogY : Rat := ((-151843509189 : Rat) / 947668118587)
theorem q11EdgeS000G009082E0LogK_exact : logRed q11EdgeS000G009082E0LogArgument = q11EdgeS000G009082E0LogK := by
  have hBridge1 : q11EdgeS000G009082E0LogArgument = N3.frac (9048439074901166433904917604612202087506321) (1562665922017164178753632733461558025000000) := rfl
  have hInt2 : (1562665922017164178753632733461558025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (674495084529652901469624401216548185028081 : Int) * 9048439074901166433904917604612202087506321 + (-3905586979722874101473738241015229851277146 : Int) * 1562665922017164178753632733461558025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G009082E0LogArgument.num = (9048439074901166433904917604612202087506321 : Int) ∧ q11EdgeS000G009082E0LogArgument.den = (1562665922017164178753632733461558025000000 : Nat) := N3.canonical hInt2 (674495084529652901469624401216548185028081) (-3905586979722874101473738241015229851277146) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9048439074901166433904917604612202087506321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9048439074901166433904917604612202087506321 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9048439074901166433904917604612202087506321 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562665922017164178753632733461558025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562665922017164178753632733461558025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562665922017164178753632733461558025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6250663688068656715014530933846232100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9048439074901166433904917604612202087506321 : Int) * 1 * (6250663688068656715014530933846232100000000 : Int) = (9048439074901166433904917604612202087506321 : Int) * 1562665922017164178753632733461558025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G009082E0LogArgument / pow2z (2 : Int)) = N3.frac (9048439074901166433904917604612202087506321) (6250663688068656715014530933846232100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6250663688068656715014530933846232100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250663688068656715014530933846232099999999 rfl
  have hInt41 : (4 : Int) * 6250663688068656715014530933846232100000000 < (9048439074901166433904917604612202087506321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2142662472428872441656629078451677862518962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G009082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G009082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G009082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9048439074901166433904917604612202087506321 : Int) - (Nat.log2 1562665922017164178753632733461558025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G009082E0LogArgument (2) he hBridge42
theorem q11EdgeS000G009082E0LogDown_exact : rdn (q11EdgeS000G009082E0LogArgument / pow2z q11EdgeS000G009082E0LogK) = q11EdgeS000G009082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G009082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G009082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G009082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082E0LogArgument = N3.frac (9048439074901166433904917604612202087506321) (1562665922017164178753632733461558025000000) := rfl
  have hInt10 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12501327376137313430029061867692464200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9048439074901166433904917604612202087506321 : Int) * 1 * (12501327376137313430029061867692464200000000 : Int) = (9048439074901166433904917604612202087506321 : Int) * 1562665922017164178753632733461558025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082E0LogArgument / pow2z q11EdgeS000G009082E0LogK) = N3.frac (9048439074901166433904917604612202087506321) (12501327376137313430029061867692464200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12501327376137313430029061867692464200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795824609398 : Int) * 12501327376137313430029061867692464200000000 ≤ (9048439074901166433904917604612202087506321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5543405597911306813589404912841643799172096 rfl
  have hInt18 : (9048439074901166433904917604612202087506321 : Int) * 1099511627776 < ((795824609398 : Int)+1) * 12501327376137313430029061867692464200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6957921778226006616439656954850820400827903 rfl
  have hBridge19 : (rdn (q11EdgeS000G009082E0LogArgument / pow2z q11EdgeS000G009082E0LogK)) = N3.frac (795824609398) 1099511627776 := root129_rdn_cert (795824609398 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G009082E0LogDown = N3.frac (397912304699) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795824609398 : Int) * 549755813888 = (397912304699 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G009082E0LogArgument / pow2z q11EdgeS000G009082E0LogK)) = q11EdgeS000G009082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G009082E0LogUp_exact : rup (q11EdgeS000G009082E0LogArgument / pow2z q11EdgeS000G009082E0LogK) = q11EdgeS000G009082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G009082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G009082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G009082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082E0LogArgument = N3.frac (9048439074901166433904917604612202087506321) (1562665922017164178753632733461558025000000) := rfl
  have hInt10 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12501327376137313430029061867692464200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9048439074901166433904917604612202087506321 : Int) * 1 * (12501327376137313430029061867692464200000000 : Int) = (9048439074901166433904917604612202087506321 : Int) * 1562665922017164178753632733461558025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082E0LogArgument / pow2z q11EdgeS000G009082E0LogK) = N3.frac (9048439074901166433904917604612202087506321) (12501327376137313430029061867692464200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12501327376137313430029061867692464200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795824609399 : Int)-1) * 12501327376137313430029061867692464200000000 < (9048439074901166433904917604612202087506321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5543405597911306813589404912841643799172095 rfl
  have hInt18 : (9048439074901166433904917604612202087506321 : Int) * 1099511627776 ≤ (795824609399 : Int) * 12501327376137313430029061867692464200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6957921778226006616439656954850820400827904 rfl
  have hBridge19 : (rup (q11EdgeS000G009082E0LogArgument / pow2z q11EdgeS000G009082E0LogK)) = N3.frac (795824609399) 1099511627776 := root129_rup_cert (795824609399 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G009082E0LogUp = N3.frac (795824609399) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795824609399 : Int) * 1099511627776 = (795824609399 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G009082E0LogArgument / pow2z q11EdgeS000G009082E0LogK)) = q11EdgeS000G009082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G009082E0LogY_exact : logCoordinate q11EdgeS000G009082E0LogDown = q11EdgeS000G009082E0LogY := by
  have hBridge1 : q11EdgeS000G009082E0LogDown = N3.frac (397912304699) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((397912304699 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-151843509189 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G009082E0LogDown - (1 : Rat)) = N3.frac (-151843509189) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((397912304699 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (947668118587 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G009082E0LogDown + (1 : Rat)) = N3.frac (947668118587) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-151843509189 : Int) * 549755813888 * (947668118587 : Int) = (-151843509189 : Int) * 549755813888 * (947668118587 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G009082E0LogDown - (1 : Rat)) / (q11EdgeS000G009082E0LogDown + (1 : Rat))) = N3.frac (-151843509189) (947668118587) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G009082E0LogDown = ((q11EdgeS000G009082E0LogDown - (1 : Rat)) / (q11EdgeS000G009082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G009082E0LogDown = N3.frac (-151843509189) (947668118587) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G009082E0LogY = N3.frac (-151843509189) (947668118587) := rfl
  have hInt23 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-151843509189 : Int) * 947668118587 = (-151843509189 : Int) * 947668118587 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G009082E0LogDown = q11EdgeS000G009082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G009082E0LogH0 : Rat := ((226872584499912595944903636355418236515304317627728316902320507616715061647637675190145994226865537826505019304568854181548 : Rat) / 224917596036856826125877277488305534018844880264460723534219757877163410956373277792037639999857712139087153405930810831865)
def q11EdgeS000G009082E0LogH1 : Rat := ((254374158330902041876206329177849431335910144801486162712230248904891049375764291543674154825930369 : Rat) / 751332451135446837101973734802235285027961179535756568692294162814003048273188412410247288292894755)
def q11EdgeS000G009082E0LogH2 : Rat := ((56817184688874597018496032274400762065562165208866842591522749765726639968 : Rat) / 278867787865390771379432738709597960454878015058541180251364846678919283465)
def q11EdgeS000G009082E0LogH3 : Rat := ((9052799175332145205454463458343444170706731242055 : Rat) / 62103461383634866581330743508074112678926781305597)
def q11EdgeS000G009082E0LogH4 : Rat := ((10086331554393936590581748 : Rat) / 88909411435636205192780331)
def q11EdgeS000G009082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G009082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G009082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G009082E0LogP1 : Rat := ((23056451282829927437721 : Rat) / 898074862986224294876569)
def q11EdgeS000G009082E0LogP2 : Rat := ((531599945757509806595507430768526144333673841 : Rat) / 806538459527725540017282383221741723102945211761)
def q11EdgeS000G009082E0LogP3 : Rat := ((12256808251313056822281712055764850614060189967912759515719654356361 : Rat) / 724331916533482523063461658985968728454228610541665403250298303062128009)
def q11EdgeS000G009082E0LogP4 : Rat := ((282598502329387368620085881975642685178364592147866989916912469548660136866136440167693281 : Rat) / 650504286697356568919457779049554359331568120810178847352635638800002639197565725030517132721121)
def q11EdgeS000G009082E0LogP5 : Rat := ((6515718601558219632437206213225937876977638250333411383061708028904251082565480933009293830256398150263357652601 : Rat) / 584201548147680067859421499969624763685311377310287593595375994486138729756813708550747116882747304257369229625794313849)
def q11EdgeS000G009082E0LogP6 : Rat := ((150229348509455833885846662516986709690263729526129193639139760851240531092325089215026698856464305198766327608251309442459365181162321 : Rat) / 524656725309067892450746348505847593297898075422303522535355089714311898096150966517610968600553929662651673799651624580926133446797343502304081)
theorem q11EdgeS000G009082E0LogH6_exact : hsum (q11EdgeS000G009082E0LogY ^ 2) 6 0 = q11EdgeS000G009082E0LogH6 := by
  have hBridge1 : q11EdgeS000G009082E0LogY = N3.frac (-151843509189) (947668118587) := rfl
  have hInt2 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151843509189 : Int) * (-151843509189 : Int) * (898074862986224294876569 : Int) = (23056451282829927437721 : Int) * 947668118587 * 947668118587 := rfl
  have hBridge6 : (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogY) = N3.frac (23056451282829927437721) (898074862986224294876569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082E0LogY ^ 2) = (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogY) := pow_two q11EdgeS000G009082E0LogY
  have hBridge8 : (q11EdgeS000G009082E0LogY ^ 2) = N3.frac (23056451282829927437721) (898074862986224294876569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G009082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G009082E0LogH5_exact : hsum (q11EdgeS000G009082E0LogY ^ 2) 5 1 = q11EdgeS000G009082E0LogH5 := by
  have hBridge1 : q11EdgeS000G009082E0LogY = N3.frac (-151843509189) (947668118587) := rfl
  have hInt2 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151843509189 : Int) * (-151843509189 : Int) * (898074862986224294876569 : Int) = (23056451282829927437721 : Int) * 947668118587 * 947668118587 := rfl
  have hBridge6 : (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogY) = N3.frac (23056451282829927437721) (898074862986224294876569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082E0LogY ^ 2) = (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogY) := pow_two q11EdgeS000G009082E0LogY
  have hBridge8 : (q11EdgeS000G009082E0LogY ^ 2) = N3.frac (23056451282829927437721) (898074862986224294876569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23056451282829927437721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 898074862986224294876569 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G009082E0LogY ^ 2) * q11EdgeS000G009082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G009082E0LogY ^ 2) * q11EdgeS000G009082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G009082E0LogY ^ 2) * q11EdgeS000G009082E0LogH6)) = q11EdgeS000G009082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082E0LogY ^ 2) 5 0 q11EdgeS000G009082E0LogH6 q11EdgeS000G009082E0LogH5 q11EdgeS000G009082E0LogH6_exact hBridge32
theorem q11EdgeS000G009082E0LogH4_exact : hsum (q11EdgeS000G009082E0LogY ^ 2) 4 2 = q11EdgeS000G009082E0LogH4 := by
  have hBridge1 : q11EdgeS000G009082E0LogY = N3.frac (-151843509189) (947668118587) := rfl
  have hInt2 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151843509189 : Int) * (-151843509189 : Int) * (898074862986224294876569 : Int) = (23056451282829927437721 : Int) * 947668118587 * 947668118587 := rfl
  have hBridge6 : (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogY) = N3.frac (23056451282829927437721) (898074862986224294876569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082E0LogY ^ 2) = (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogY) := pow_two q11EdgeS000G009082E0LogY
  have hBridge8 : (q11EdgeS000G009082E0LogY ^ 2) = N3.frac (23056451282829927437721) (898074862986224294876569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082E0LogH4 = N3.frac (10086331554393936590581748) (88909411435636205192780331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9878823492848467243642259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23056451282829927437721 : Int) * (1 : Int) * (9878823492848467243642259 : Int) = (23056451282829927437721 : Int) * 898074862986224294876569 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G009082E0LogY ^ 2) * q11EdgeS000G009082E0LogH5) = N3.frac (23056451282829927437721) (9878823492848467243642259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9878823492848467243642259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88909411435636205192780331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9878823492848467243642259 + (23056451282829927437721 : Int) * 9) * (88909411435636205192780331 : Int) = (10086331554393936590581748 : Int) * 9 * 9878823492848467243642259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G009082E0LogY ^ 2) * q11EdgeS000G009082E0LogH5)) = N3.frac (10086331554393936590581748) (88909411435636205192780331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88909411435636205192780331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88909411435636205192780331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10086331554393936590581748 : Int) * 88909411435636205192780331 = (10086331554393936590581748 : Int) * 88909411435636205192780331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G009082E0LogY ^ 2) * q11EdgeS000G009082E0LogH5)) = q11EdgeS000G009082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082E0LogY ^ 2) 4 1 q11EdgeS000G009082E0LogH5 q11EdgeS000G009082E0LogH4 q11EdgeS000G009082E0LogH5_exact hBridge32
theorem q11EdgeS000G009082E0LogH3_exact : hsum (q11EdgeS000G009082E0LogY ^ 2) 3 3 = q11EdgeS000G009082E0LogH3 := by
  have hBridge1 : q11EdgeS000G009082E0LogY = N3.frac (-151843509189) (947668118587) := rfl
  have hInt2 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151843509189 : Int) * (-151843509189 : Int) * (898074862986224294876569 : Int) = (23056451282829927437721 : Int) * 947668118587 * 947668118587 := rfl
  have hBridge6 : (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogY) = N3.frac (23056451282829927437721) (898074862986224294876569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082E0LogY ^ 2) = (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogY) := pow_two q11EdgeS000G009082E0LogY
  have hBridge8 : (q11EdgeS000G009082E0LogY ^ 2) = N3.frac (23056451282829927437721) (898074862986224294876569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082E0LogH3 = N3.frac (9052799175332145205454463458343444170706731242055) (62103461383634866581330743508074112678926781305597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082E0LogH4 = N3.frac (10086331554393936590581748) (88909411435636205192780331) := rfl
  have hInt19 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88909411435636205192780331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8871923054804980940190106215439158954132397329371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23056451282829927437721 : Int) * (10086331554393936590581748 : Int) * (8871923054804980940190106215439158954132397329371 : Int) = (25839445789594895037765320414897888082047701812 : Int) * 898074862986224294876569 * 88909411435636205192780331 := rfl
  have hBridge23 : ((q11EdgeS000G009082E0LogY ^ 2) * q11EdgeS000G009082E0LogH4) = N3.frac (25839445789594895037765320414897888082047701812) (8871923054804980940190106215439158954132397329371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8871923054804980940190106215439158954132397329371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (62103461383634866581330743508074112678926781305597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8871923054804980940190106215439158954132397329371 + (25839445789594895037765320414897888082047701812 : Int) * 7) * (62103461383634866581330743508074112678926781305597 : Int) = (9052799175332145205454463458343444170706731242055 : Int) * 7 * 8871923054804980940190106215439158954132397329371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G009082E0LogY ^ 2) * q11EdgeS000G009082E0LogH4)) = N3.frac (9052799175332145205454463458343444170706731242055) (62103461383634866581330743508074112678926781305597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62103461383634866581330743508074112678926781305597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (62103461383634866581330743508074112678926781305597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9052799175332145205454463458343444170706731242055 : Int) * 62103461383634866581330743508074112678926781305597 = (9052799175332145205454463458343444170706731242055 : Int) * 62103461383634866581330743508074112678926781305597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G009082E0LogY ^ 2) * q11EdgeS000G009082E0LogH4)) = q11EdgeS000G009082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082E0LogY ^ 2) 3 2 q11EdgeS000G009082E0LogH4 q11EdgeS000G009082E0LogH3 q11EdgeS000G009082E0LogH4_exact hBridge32
theorem q11EdgeS000G009082E0LogH2_exact : hsum (q11EdgeS000G009082E0LogY ^ 2) 2 4 = q11EdgeS000G009082E0LogH2 := by
  have hBridge1 : q11EdgeS000G009082E0LogY = N3.frac (-151843509189) (947668118587) := rfl
  have hInt2 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151843509189 : Int) * (-151843509189 : Int) * (898074862986224294876569 : Int) = (23056451282829927437721 : Int) * 947668118587 * 947668118587 := rfl
  have hBridge6 : (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogY) = N3.frac (23056451282829927437721) (898074862986224294876569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082E0LogY ^ 2) = (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogY) := pow_two q11EdgeS000G009082E0LogY
  have hBridge8 : (q11EdgeS000G009082E0LogY ^ 2) = N3.frac (23056451282829927437721) (898074862986224294876569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082E0LogH2 = N3.frac (56817184688874597018496032274400762065562165208866842591522749765726639968) (278867787865390771379432738709597960454878015058541180251364846678919283465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082E0LogH3 = N3.frac (9052799175332145205454463458343444170706731242055) (62103461383634866581330743508074112678926781305597) := rfl
  have hInt19 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (62103461383634866581330743508074112678926781305597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55773557573078154275886547741919592090975603011708236050272969335783856693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23056451282829927437721 : Int) * (9052799175332145205454463458343444170706731242055 : Int) * (55773557573078154275886547741919592090975603011708236050272969335783856693 : Int) = (208725423159288548521896906496233994917312439431721308249956085988556655 : Int) * 898074862986224294876569 * 62103461383634866581330743508074112678926781305597 := rfl
  have hBridge23 : ((q11EdgeS000G009082E0LogY ^ 2) * q11EdgeS000G009082E0LogH3) = N3.frac (208725423159288548521896906496233994917312439431721308249956085988556655) (55773557573078154275886547741919592090975603011708236050272969335783856693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55773557573078154275886547741919592090975603011708236050272969335783856693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (278867787865390771379432738709597960454878015058541180251364846678919283465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55773557573078154275886547741919592090975603011708236050272969335783856693 + (208725423159288548521896906496233994917312439431721308249956085988556655 : Int) * 5) * (278867787865390771379432738709597960454878015058541180251364846678919283465 : Int) = (56817184688874597018496032274400762065562165208866842591522749765726639968 : Int) * 5 * 55773557573078154275886547741919592090975603011708236050272969335783856693 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G009082E0LogY ^ 2) * q11EdgeS000G009082E0LogH3)) = N3.frac (56817184688874597018496032274400762065562165208866842591522749765726639968) (278867787865390771379432738709597960454878015058541180251364846678919283465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (278867787865390771379432738709597960454878015058541180251364846678919283465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (278867787865390771379432738709597960454878015058541180251364846678919283465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56817184688874597018496032274400762065562165208866842591522749765726639968 : Int) * 278867787865390771379432738709597960454878015058541180251364846678919283465 = (56817184688874597018496032274400762065562165208866842591522749765726639968 : Int) * 278867787865390771379432738709597960454878015058541180251364846678919283465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G009082E0LogY ^ 2) * q11EdgeS000G009082E0LogH3)) = q11EdgeS000G009082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082E0LogY ^ 2) 2 3 q11EdgeS000G009082E0LogH3 q11EdgeS000G009082E0LogH2 q11EdgeS000G009082E0LogH3_exact hBridge32
theorem q11EdgeS000G009082E0LogH1_exact : hsum (q11EdgeS000G009082E0LogY ^ 2) 1 5 = q11EdgeS000G009082E0LogH1 := by
  have hBridge1 : q11EdgeS000G009082E0LogY = N3.frac (-151843509189) (947668118587) := rfl
  have hInt2 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151843509189 : Int) * (-151843509189 : Int) * (898074862986224294876569 : Int) = (23056451282829927437721 : Int) * 947668118587 * 947668118587 := rfl
  have hBridge6 : (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogY) = N3.frac (23056451282829927437721) (898074862986224294876569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082E0LogY ^ 2) = (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogY) := pow_two q11EdgeS000G009082E0LogY
  have hBridge8 : (q11EdgeS000G009082E0LogY ^ 2) = N3.frac (23056451282829927437721) (898074862986224294876569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082E0LogH1 = N3.frac (254374158330902041876206329177849431335910144801486162712230248904891049375764291543674154825930369) (751332451135446837101973734802235285027961179535756568692294162814003048273188412410247288292894755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082E0LogH2 = N3.frac (56817184688874597018496032274400762065562165208866842591522749765726639968) (278867787865390771379432738709597960454878015058541180251364846678919283465) := rfl
  have hInt19 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (278867787865390771379432738709597960454878015058541180251364846678919283465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (250444150378482279033991244934078428342653726511918856230764720938001016091062804136749096097631585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23056451282829927437721 : Int) * (56817184688874597018496032274400762065562165208866842591522749765726639968 : Int) * (250444150378482279033991244934078428342653726511918856230764720938001016091062804136749096097631585 : Int) = (1310002650806587614071694747923667664418806096522435493821842655630011094900495802308352909432928 : Int) * 898074862986224294876569 * 278867787865390771379432738709597960454878015058541180251364846678919283465 := rfl
  have hBridge23 : ((q11EdgeS000G009082E0LogY ^ 2) * q11EdgeS000G009082E0LogH2) = N3.frac (1310002650806587614071694747923667664418806096522435493821842655630011094900495802308352909432928) (250444150378482279033991244934078428342653726511918856230764720938001016091062804136749096097631585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (250444150378482279033991244934078428342653726511918856230764720938001016091062804136749096097631585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (751332451135446837101973734802235285027961179535756568692294162814003048273188412410247288292894755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 250444150378482279033991244934078428342653726511918856230764720938001016091062804136749096097631585 + (1310002650806587614071694747923667664418806096522435493821842655630011094900495802308352909432928 : Int) * 3) * (751332451135446837101973734802235285027961179535756568692294162814003048273188412410247288292894755 : Int) = (254374158330902041876206329177849431335910144801486162712230248904891049375764291543674154825930369 : Int) * 3 * 250444150378482279033991244934078428342653726511918856230764720938001016091062804136749096097631585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G009082E0LogY ^ 2) * q11EdgeS000G009082E0LogH2)) = N3.frac (254374158330902041876206329177849431335910144801486162712230248904891049375764291543674154825930369) (751332451135446837101973734802235285027961179535756568692294162814003048273188412410247288292894755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (751332451135446837101973734802235285027961179535756568692294162814003048273188412410247288292894755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (751332451135446837101973734802235285027961179535756568692294162814003048273188412410247288292894755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (254374158330902041876206329177849431335910144801486162712230248904891049375764291543674154825930369 : Int) * 751332451135446837101973734802235285027961179535756568692294162814003048273188412410247288292894755 = (254374158330902041876206329177849431335910144801486162712230248904891049375764291543674154825930369 : Int) * 751332451135446837101973734802235285027961179535756568692294162814003048273188412410247288292894755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G009082E0LogY ^ 2) * q11EdgeS000G009082E0LogH2)) = q11EdgeS000G009082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082E0LogY ^ 2) 1 4 q11EdgeS000G009082E0LogH2 q11EdgeS000G009082E0LogH1 q11EdgeS000G009082E0LogH2_exact hBridge32
theorem q11EdgeS000G009082E0LogH0_exact : hsum (q11EdgeS000G009082E0LogY ^ 2) 0 6 = q11EdgeS000G009082E0LogH0 := by
  have hBridge1 : q11EdgeS000G009082E0LogY = N3.frac (-151843509189) (947668118587) := rfl
  have hInt2 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151843509189 : Int) * (-151843509189 : Int) * (898074862986224294876569 : Int) = (23056451282829927437721 : Int) * 947668118587 * 947668118587 := rfl
  have hBridge6 : (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogY) = N3.frac (23056451282829927437721) (898074862986224294876569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082E0LogY ^ 2) = (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogY) := pow_two q11EdgeS000G009082E0LogY
  have hBridge8 : (q11EdgeS000G009082E0LogY ^ 2) = N3.frac (23056451282829927437721) (898074862986224294876569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082E0LogH0 = N3.frac (226872584499912595944903636355418236515304317627728316902320507616715061647637675190145994226865537826505019304568854181548) (224917596036856826125877277488305534018844880264460723534219757877163410956373277792037639999857712139087153405930810831865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082E0LogH1 = N3.frac (254374158330902041876206329177849431335910144801486162712230248904891049375764291543674154825930369) (751332451135446837101973734802235285027961179535756568692294162814003048273188412410247288292894755) := rfl
  have hInt19 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (751332451135446837101973734802235285027961179535756568692294162814003048273188412410247288292894755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (224917596036856826125877277488305534018844880264460723534219757877163410956373277792037639999857712139087153405930810831865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23056451282829927437721 : Int) * (254374158330902041876206329177849431335910144801486162712230248904891049375764291543674154825930369 : Int) * (224917596036856826125877277488305534018844880264460723534219757877163410956373277792037639999857712139087153405930810831865 : Int) = (1954988463055769819026358867112702496459437363267593368100749739551650691264397398108354227007825687417865898638043349683 : Int) * 898074862986224294876569 * 751332451135446837101973734802235285027961179535756568692294162814003048273188412410247288292894755 := rfl
  have hBridge23 : ((q11EdgeS000G009082E0LogY ^ 2) * q11EdgeS000G009082E0LogH1) = N3.frac (1954988463055769819026358867112702496459437363267593368100749739551650691264397398108354227007825687417865898638043349683) (224917596036856826125877277488305534018844880264460723534219757877163410956373277792037639999857712139087153405930810831865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (224917596036856826125877277488305534018844880264460723534219757877163410956373277792037639999857712139087153405930810831865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (224917596036856826125877277488305534018844880264460723534219757877163410956373277792037639999857712139087153405930810831865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 224917596036856826125877277488305534018844880264460723534219757877163410956373277792037639999857712139087153405930810831865 + (1954988463055769819026358867112702496459437363267593368100749739551650691264397398108354227007825687417865898638043349683 : Int) * 1) * (224917596036856826125877277488305534018844880264460723534219757877163410956373277792037639999857712139087153405930810831865 : Int) = (226872584499912595944903636355418236515304317627728316902320507616715061647637675190145994226865537826505019304568854181548 : Int) * 1 * 224917596036856826125877277488305534018844880264460723534219757877163410956373277792037639999857712139087153405930810831865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G009082E0LogY ^ 2) * q11EdgeS000G009082E0LogH1)) = N3.frac (226872584499912595944903636355418236515304317627728316902320507616715061647637675190145994226865537826505019304568854181548) (224917596036856826125877277488305534018844880264460723534219757877163410956373277792037639999857712139087153405930810831865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (224917596036856826125877277488305534018844880264460723534219757877163410956373277792037639999857712139087153405930810831865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (224917596036856826125877277488305534018844880264460723534219757877163410956373277792037639999857712139087153405930810831865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (226872584499912595944903636355418236515304317627728316902320507616715061647637675190145994226865537826505019304568854181548 : Int) * 224917596036856826125877277488305534018844880264460723534219757877163410956373277792037639999857712139087153405930810831865 = (226872584499912595944903636355418236515304317627728316902320507616715061647637675190145994226865537826505019304568854181548 : Int) * 224917596036856826125877277488305534018844880264460723534219757877163410956373277792037639999857712139087153405930810831865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G009082E0LogY ^ 2) * q11EdgeS000G009082E0LogH1)) = q11EdgeS000G009082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082E0LogY ^ 2) 0 5 q11EdgeS000G009082E0LogH1 q11EdgeS000G009082E0LogH0 q11EdgeS000G009082E0LogH1_exact hBridge32
theorem q11EdgeS000G009082E0LogP0_exact : (q11EdgeS000G009082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G009082E0LogP0 := by
  have hBridge1 : q11EdgeS000G009082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G009082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G009082E0LogP1_exact : (q11EdgeS000G009082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G009082E0LogP1 := by
  have hBridge1 : q11EdgeS000G009082E0LogP1 = N3.frac (23056451282829927437721) (898074862986224294876569) := rfl
  have hBridge2 : q11EdgeS000G009082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G009082E0LogY = N3.frac (-151843509189) (947668118587) := rfl
  have hInt4 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151843509189 : Int) * (-151843509189 : Int) * (898074862986224294876569 : Int) = (23056451282829927437721 : Int) * 947668118587 * 947668118587 := rfl
  have hBridge8 : (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogY) = N3.frac (23056451282829927437721) (898074862986224294876569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082E0LogY ^ 2) = (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogY) := pow_two q11EdgeS000G009082E0LogY
  have hBridge10 : (q11EdgeS000G009082E0LogY ^ 2) = N3.frac (23056451282829927437721) (898074862986224294876569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23056451282829927437721 : Int) * (898074862986224294876569 : Int) = (23056451282829927437721 : Int) * 1 * 898074862986224294876569 := rfl
  have hBridge15 : (q11EdgeS000G009082E0LogP0 * (q11EdgeS000G009082E0LogY ^ 2)) = N3.frac (23056451282829927437721) (898074862986224294876569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23056451282829927437721 : Int) * 898074862986224294876569 = (23056451282829927437721 : Int) * 898074862986224294876569 := rfl
  have hBridge19 : (q11EdgeS000G009082E0LogP0 * (q11EdgeS000G009082E0LogY ^ 2)) = q11EdgeS000G009082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082E0LogY ^ 2) 0 q11EdgeS000G009082E0LogP0 q11EdgeS000G009082E0LogP1 q11EdgeS000G009082E0LogP0_exact hBridge19
theorem q11EdgeS000G009082E0LogP2_exact : (q11EdgeS000G009082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G009082E0LogP2 := by
  have hBridge1 : q11EdgeS000G009082E0LogP2 = N3.frac (531599945757509806595507430768526144333673841) (806538459527725540017282383221741723102945211761) := rfl
  have hBridge2 : q11EdgeS000G009082E0LogP1 = N3.frac (23056451282829927437721) (898074862986224294876569) := rfl
  have hBridge3 : q11EdgeS000G009082E0LogY = N3.frac (-151843509189) (947668118587) := rfl
  have hInt4 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151843509189 : Int) * (-151843509189 : Int) * (898074862986224294876569 : Int) = (23056451282829927437721 : Int) * 947668118587 * 947668118587 := rfl
  have hBridge8 : (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogY) = N3.frac (23056451282829927437721) (898074862986224294876569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082E0LogY ^ 2) = (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogY) := pow_two q11EdgeS000G009082E0LogY
  have hBridge10 : (q11EdgeS000G009082E0LogY ^ 2) = N3.frac (23056451282829927437721) (898074862986224294876569) := hBridge9.trans hBridge8
  have hInt11 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (806538459527725540017282383221741723102945211761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23056451282829927437721 : Int) * (23056451282829927437721 : Int) * (806538459527725540017282383221741723102945211761 : Int) = (531599945757509806595507430768526144333673841 : Int) * 898074862986224294876569 * 898074862986224294876569 := rfl
  have hBridge15 : (q11EdgeS000G009082E0LogP1 * (q11EdgeS000G009082E0LogY ^ 2)) = N3.frac (531599945757509806595507430768526144333673841) (806538459527725540017282383221741723102945211761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (806538459527725540017282383221741723102945211761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (806538459527725540017282383221741723102945211761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (531599945757509806595507430768526144333673841 : Int) * 806538459527725540017282383221741723102945211761 = (531599945757509806595507430768526144333673841 : Int) * 806538459527725540017282383221741723102945211761 := rfl
  have hBridge19 : (q11EdgeS000G009082E0LogP1 * (q11EdgeS000G009082E0LogY ^ 2)) = q11EdgeS000G009082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082E0LogY ^ 2) 1 q11EdgeS000G009082E0LogP1 q11EdgeS000G009082E0LogP2 q11EdgeS000G009082E0LogP1_exact hBridge19
theorem q11EdgeS000G009082E0LogP3_exact : (q11EdgeS000G009082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G009082E0LogP3 := by
  have hBridge1 : q11EdgeS000G009082E0LogP3 = N3.frac (12256808251313056822281712055764850614060189967912759515719654356361) (724331916533482523063461658985968728454228610541665403250298303062128009) := rfl
  have hBridge2 : q11EdgeS000G009082E0LogP2 = N3.frac (531599945757509806595507430768526144333673841) (806538459527725540017282383221741723102945211761) := rfl
  have hBridge3 : q11EdgeS000G009082E0LogY = N3.frac (-151843509189) (947668118587) := rfl
  have hInt4 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151843509189 : Int) * (-151843509189 : Int) * (898074862986224294876569 : Int) = (23056451282829927437721 : Int) * 947668118587 * 947668118587 := rfl
  have hBridge8 : (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogY) = N3.frac (23056451282829927437721) (898074862986224294876569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082E0LogY ^ 2) = (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogY) := pow_two q11EdgeS000G009082E0LogY
  have hBridge10 : (q11EdgeS000G009082E0LogY ^ 2) = N3.frac (23056451282829927437721) (898074862986224294876569) := hBridge9.trans hBridge8
  have hInt11 : (806538459527725540017282383221741723102945211761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (724331916533482523063461658985968728454228610541665403250298303062128009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (531599945757509806595507430768526144333673841 : Int) * (23056451282829927437721 : Int) * (724331916533482523063461658985968728454228610541665403250298303062128009 : Int) = (12256808251313056822281712055764850614060189967912759515719654356361 : Int) * 806538459527725540017282383221741723102945211761 * 898074862986224294876569 := rfl
  have hBridge15 : (q11EdgeS000G009082E0LogP2 * (q11EdgeS000G009082E0LogY ^ 2)) = N3.frac (12256808251313056822281712055764850614060189967912759515719654356361) (724331916533482523063461658985968728454228610541665403250298303062128009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (724331916533482523063461658985968728454228610541665403250298303062128009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (724331916533482523063461658985968728454228610541665403250298303062128009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12256808251313056822281712055764850614060189967912759515719654356361 : Int) * 724331916533482523063461658985968728454228610541665403250298303062128009 = (12256808251313056822281712055764850614060189967912759515719654356361 : Int) * 724331916533482523063461658985968728454228610541665403250298303062128009 := rfl
  have hBridge19 : (q11EdgeS000G009082E0LogP2 * (q11EdgeS000G009082E0LogY ^ 2)) = q11EdgeS000G009082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082E0LogY ^ 2) 2 q11EdgeS000G009082E0LogP2 q11EdgeS000G009082E0LogP3 q11EdgeS000G009082E0LogP2_exact hBridge19
theorem q11EdgeS000G009082E0LogP4_exact : (q11EdgeS000G009082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G009082E0LogP4 := by
  have hBridge1 : q11EdgeS000G009082E0LogP4 = N3.frac (282598502329387368620085881975642685178364592147866989916912469548660136866136440167693281) (650504286697356568919457779049554359331568120810178847352635638800002639197565725030517132721121) := rfl
  have hBridge2 : q11EdgeS000G009082E0LogP3 = N3.frac (12256808251313056822281712055764850614060189967912759515719654356361) (724331916533482523063461658985968728454228610541665403250298303062128009) := rfl
  have hBridge3 : q11EdgeS000G009082E0LogY = N3.frac (-151843509189) (947668118587) := rfl
  have hInt4 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151843509189 : Int) * (-151843509189 : Int) * (898074862986224294876569 : Int) = (23056451282829927437721 : Int) * 947668118587 * 947668118587 := rfl
  have hBridge8 : (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogY) = N3.frac (23056451282829927437721) (898074862986224294876569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082E0LogY ^ 2) = (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogY) := pow_two q11EdgeS000G009082E0LogY
  have hBridge10 : (q11EdgeS000G009082E0LogY ^ 2) = N3.frac (23056451282829927437721) (898074862986224294876569) := hBridge9.trans hBridge8
  have hInt11 : (724331916533482523063461658985968728454228610541665403250298303062128009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (650504286697356568919457779049554359331568120810178847352635638800002639197565725030517132721121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12256808251313056822281712055764850614060189967912759515719654356361 : Int) * (23056451282829927437721 : Int) * (650504286697356568919457779049554359331568120810178847352635638800002639197565725030517132721121 : Int) = (282598502329387368620085881975642685178364592147866989916912469548660136866136440167693281 : Int) * 724331916533482523063461658985968728454228610541665403250298303062128009 * 898074862986224294876569 := rfl
  have hBridge15 : (q11EdgeS000G009082E0LogP3 * (q11EdgeS000G009082E0LogY ^ 2)) = N3.frac (282598502329387368620085881975642685178364592147866989916912469548660136866136440167693281) (650504286697356568919457779049554359331568120810178847352635638800002639197565725030517132721121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (650504286697356568919457779049554359331568120810178847352635638800002639197565725030517132721121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (650504286697356568919457779049554359331568120810178847352635638800002639197565725030517132721121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (282598502329387368620085881975642685178364592147866989916912469548660136866136440167693281 : Int) * 650504286697356568919457779049554359331568120810178847352635638800002639197565725030517132721121 = (282598502329387368620085881975642685178364592147866989916912469548660136866136440167693281 : Int) * 650504286697356568919457779049554359331568120810178847352635638800002639197565725030517132721121 := rfl
  have hBridge19 : (q11EdgeS000G009082E0LogP3 * (q11EdgeS000G009082E0LogY ^ 2)) = q11EdgeS000G009082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082E0LogY ^ 2) 3 q11EdgeS000G009082E0LogP3 q11EdgeS000G009082E0LogP4 q11EdgeS000G009082E0LogP3_exact hBridge19
theorem q11EdgeS000G009082E0LogP5_exact : (q11EdgeS000G009082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G009082E0LogP5 := by
  have hBridge1 : q11EdgeS000G009082E0LogP5 = N3.frac (6515718601558219632437206213225937876977638250333411383061708028904251082565480933009293830256398150263357652601) (584201548147680067859421499969624763685311377310287593595375994486138729756813708550747116882747304257369229625794313849) := rfl
  have hBridge2 : q11EdgeS000G009082E0LogP4 = N3.frac (282598502329387368620085881975642685178364592147866989916912469548660136866136440167693281) (650504286697356568919457779049554359331568120810178847352635638800002639197565725030517132721121) := rfl
  have hBridge3 : q11EdgeS000G009082E0LogY = N3.frac (-151843509189) (947668118587) := rfl
  have hInt4 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151843509189 : Int) * (-151843509189 : Int) * (898074862986224294876569 : Int) = (23056451282829927437721 : Int) * 947668118587 * 947668118587 := rfl
  have hBridge8 : (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogY) = N3.frac (23056451282829927437721) (898074862986224294876569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082E0LogY ^ 2) = (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogY) := pow_two q11EdgeS000G009082E0LogY
  have hBridge10 : (q11EdgeS000G009082E0LogY ^ 2) = N3.frac (23056451282829927437721) (898074862986224294876569) := hBridge9.trans hBridge8
  have hInt11 : (650504286697356568919457779049554359331568120810178847352635638800002639197565725030517132721121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (584201548147680067859421499969624763685311377310287593595375994486138729756813708550747116882747304257369229625794313849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (282598502329387368620085881975642685178364592147866989916912469548660136866136440167693281 : Int) * (23056451282829927437721 : Int) * (584201548147680067859421499969624763685311377310287593595375994486138729756813708550747116882747304257369229625794313849 : Int) = (6515718601558219632437206213225937876977638250333411383061708028904251082565480933009293830256398150263357652601 : Int) * 650504286697356568919457779049554359331568120810178847352635638800002639197565725030517132721121 * 898074862986224294876569 := rfl
  have hBridge15 : (q11EdgeS000G009082E0LogP4 * (q11EdgeS000G009082E0LogY ^ 2)) = N3.frac (6515718601558219632437206213225937876977638250333411383061708028904251082565480933009293830256398150263357652601) (584201548147680067859421499969624763685311377310287593595375994486138729756813708550747116882747304257369229625794313849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (584201548147680067859421499969624763685311377310287593595375994486138729756813708550747116882747304257369229625794313849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (584201548147680067859421499969624763685311377310287593595375994486138729756813708550747116882747304257369229625794313849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6515718601558219632437206213225937876977638250333411383061708028904251082565480933009293830256398150263357652601 : Int) * 584201548147680067859421499969624763685311377310287593595375994486138729756813708550747116882747304257369229625794313849 = (6515718601558219632437206213225937876977638250333411383061708028904251082565480933009293830256398150263357652601 : Int) * 584201548147680067859421499969624763685311377310287593595375994486138729756813708550747116882747304257369229625794313849 := rfl
  have hBridge19 : (q11EdgeS000G009082E0LogP4 * (q11EdgeS000G009082E0LogY ^ 2)) = q11EdgeS000G009082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082E0LogY ^ 2) 4 q11EdgeS000G009082E0LogP4 q11EdgeS000G009082E0LogP5 q11EdgeS000G009082E0LogP4_exact hBridge19
theorem q11EdgeS000G009082E0LogP6_exact : (q11EdgeS000G009082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G009082E0LogP6 := by
  have hBridge1 : q11EdgeS000G009082E0LogP6 = N3.frac (150229348509455833885846662516986709690263729526129193639139760851240531092325089215026698856464305198766327608251309442459365181162321) (524656725309067892450746348505847593297898075422303522535355089714311898096150966517610968600553929662651673799651624580926133446797343502304081) := rfl
  have hBridge2 : q11EdgeS000G009082E0LogP5 = N3.frac (6515718601558219632437206213225937876977638250333411383061708028904251082565480933009293830256398150263357652601) (584201548147680067859421499969624763685311377310287593595375994486138729756813708550747116882747304257369229625794313849) := rfl
  have hBridge3 : q11EdgeS000G009082E0LogY = N3.frac (-151843509189) (947668118587) := rfl
  have hInt4 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151843509189 : Int) * (-151843509189 : Int) * (898074862986224294876569 : Int) = (23056451282829927437721 : Int) * 947668118587 * 947668118587 := rfl
  have hBridge8 : (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogY) = N3.frac (23056451282829927437721) (898074862986224294876569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082E0LogY ^ 2) = (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogY) := pow_two q11EdgeS000G009082E0LogY
  have hBridge10 : (q11EdgeS000G009082E0LogY ^ 2) = N3.frac (23056451282829927437721) (898074862986224294876569) := hBridge9.trans hBridge8
  have hInt11 : (584201548147680067859421499969624763685311377310287593595375994486138729756813708550747116882747304257369229625794313849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (524656725309067892450746348505847593297898075422303522535355089714311898096150966517610968600553929662651673799651624580926133446797343502304081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6515718601558219632437206213225937876977638250333411383061708028904251082565480933009293830256398150263357652601 : Int) * (23056451282829927437721 : Int) * (524656725309067892450746348505847593297898075422303522535355089714311898096150966517610968600553929662651673799651624580926133446797343502304081 : Int) = (150229348509455833885846662516986709690263729526129193639139760851240531092325089215026698856464305198766327608251309442459365181162321 : Int) * 584201548147680067859421499969624763685311377310287593595375994486138729756813708550747116882747304257369229625794313849 * 898074862986224294876569 := rfl
  have hBridge15 : (q11EdgeS000G009082E0LogP5 * (q11EdgeS000G009082E0LogY ^ 2)) = N3.frac (150229348509455833885846662516986709690263729526129193639139760851240531092325089215026698856464305198766327608251309442459365181162321) (524656725309067892450746348505847593297898075422303522535355089714311898096150966517610968600553929662651673799651624580926133446797343502304081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (524656725309067892450746348505847593297898075422303522535355089714311898096150966517610968600553929662651673799651624580926133446797343502304081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (524656725309067892450746348505847593297898075422303522535355089714311898096150966517610968600553929662651673799651624580926133446797343502304081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (150229348509455833885846662516986709690263729526129193639139760851240531092325089215026698856464305198766327608251309442459365181162321 : Int) * 524656725309067892450746348505847593297898075422303522535355089714311898096150966517610968600553929662651673799651624580926133446797343502304081 = (150229348509455833885846662516986709690263729526129193639139760851240531092325089215026698856464305198766327608251309442459365181162321 : Int) * 524656725309067892450746348505847593297898075422303522535355089714311898096150966517610968600553929662651673799651624580926133446797343502304081 := rfl
  have hBridge19 : (q11EdgeS000G009082E0LogP5 * (q11EdgeS000G009082E0LogY ^ 2)) = q11EdgeS000G009082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082E0LogY ^ 2) 5 q11EdgeS000G009082E0LogP5 q11EdgeS000G009082E0LogP6 q11EdgeS000G009082E0LogP5_exact hBridge19
def q11EdgeS000G009082E0LogPositive : QI := ⟨((965480598365 : Rat) / 549755813888), ((1930961196939 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G009082E0LogPositive_exact : logPos q11EdgeS000G009082E0LogArgument q11EdgeS000G009082E0LogK = q11EdgeS000G009082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G009082E0LogArgument q11EdgeS000G009082E0LogK q11EdgeS000G009082E0LogDown q11EdgeS000G009082E0LogUp q11EdgeS000G009082E0LogY q11EdgeS000G009082E0LogH0 q11EdgeS000G009082E0LogP6 q11EdgeS000G009082E0LogPositive
    q11EdgeS000G009082E0LogDown_exact q11EdgeS000G009082E0LogUp_exact q11EdgeS000G009082E0LogY_exact q11EdgeS000G009082E0LogH0_exact q11EdgeS000G009082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082E0LogDown = N3.frac (397912304699) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G009082E0LogUp = N3.frac (795824609399) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G009082E0LogY = N3.frac (-151843509189) (947668118587) := rfl
  have hBridge7 : q11EdgeS000G009082E0LogH0 = N3.frac (226872584499912595944903636355418236515304317627728316902320507616715061647637675190145994226865537826505019304568854181548) (224917596036856826125877277488305534018844880264460723534219757877163410956373277792037639999857712139087153405930810831865) := rfl
  have hBridge8 : q11EdgeS000G009082E0LogP6 = N3.frac (150229348509455833885846662516986709690263729526129193639139760851240531092325089215026698856464305198766327608251309442459365181162321) (524656725309067892450746348505847593297898075422303522535355089714311898096150966517610968600553929662651673799651624580926133446797343502304081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (397912304699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397912304698 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G009082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (947668118587 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 947668118586 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-151843509189 : Int) * 1 < (0 : Int) * 947668118587 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151843509188 rfl
  have hBridge16 : q11EdgeS000G009082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G009082E0LogY) = N3.frac (151843509189) (947668118587) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-151843509189) (947668118587))
  have hInt18 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (224917596036856826125877277488305534018844880264460723534219757877163410956373277792037639999857712139087153405930810831865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (213147235073358995923798307592196234318259052683218780871830791260454122713381766502062619747752773010550953931819900588528904938374755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-151843509189 : Int) * (226872584499912595944903636355418236515304317627728316902320507616715061647637675190145994226865537826505019304568854181548 : Int) * (213147235073358995923798307592196234318259052683218780871830791260454122713381766502062619747752773010550953931819900588528904938374755 : Int) = (-34449129369244657232056819444653463466249786492837339368753008013721817953287772812877530596638598243626341986527923199599084812244572 : Int) * 947668118587 * 224917596036856826125877277488305534018844880264460723534219757877163410956373277792037639999857712139087153405930810831865 := rfl
  have hBridge22 : (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogH0) = N3.frac (-34449129369244657232056819444653463466249786492837339368753008013721817953287772812877530596638598243626341986527923199599084812244572) (213147235073358995923798307592196234318259052683218780871830791260454122713381766502062619747752773010550953931819900588528904938374755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (213147235073358995923798307592196234318259052683218780871830791260454122713381766502062619747752773010550953931819900588528904938374755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (213147235073358995923798307592196234318259052683218780871830791260454122713381766502062619747752773010550953931819900588528904938374755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-34449129369244657232056819444653463466249786492837339368753008013721817953287772812877530596638598243626341986527923199599084812244572 : Int) * (213147235073358995923798307592196234318259052683218780871830791260454122713381766502062619747752773010550953931819900588528904938374755 : Int) = (-68898258738489314464113638889306926932499572985674678737506016027443635906575545625755061193277196487252683973055846399198169624489144 : Int) * 1 * 213147235073358995923798307592196234318259052683218780871830791260454122713381766502062619747752773010550953931819900588528904938374755 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogH0)) = N3.frac (-68898258738489314464113638889306926932499572985674678737506016027443635906575545625755061193277196487252683973055846399198169624489144) (213147235073358995923798307592196234318259052683218780871830791260454122713381766502062619747752773010550953931819900588528904938374755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (524656725309067892450746348505847593297898075422303522535355089714311898096150966517610968600553929662651673799651624580926133446797343502304081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (497200451777660835729448052652496807308381019757142604698742714059536551796088253666066017815681674849434643311242296642644311209546931977498077740842053547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151843509189 : Int) * (150229348509455833885846662516986709690263729526129193639139760851240531092325089215026698856464305198766327608251309442459365181162321 : Int) * (497200451777660835729448052652496807308381019757142604698742714059536551796088253666066017815681674849434643311242296642644311209546931977498077740842053547 : Int) = (22811351460853040366035215276943053321444435958134208829945878626870604044966704891597151344691873518499375337647292097547361083644927538464067669 : Int) * 947668118587 * 524656725309067892450746348505847593297898075422303522535355089714311898096150966517610968600553929662651673799651624580926133446797343502304081 := rfl
  have hBridge32 : ((-q11EdgeS000G009082E0LogY) * q11EdgeS000G009082E0LogP6) = N3.frac (22811351460853040366035215276943053321444435958134208829945878626870604044966704891597151344691873518499375337647292097547361083644927538464067669) (497200451777660835729448052652496807308381019757142604698742714059536551796088253666066017815681674849434643311242296642644311209546931977498077740842053547) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (947668118587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-151843509189 : Int) * (-151843509189 : Int) * (898074862986224294876569 : Int) = (23056451282829927437721 : Int) * 947668118587 * 947668118587 := rfl
  have hBridge37 : (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogY) = N3.frac (23056451282829927437721) (898074862986224294876569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G009082E0LogY ^ 2) = (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogY) := pow_two q11EdgeS000G009082E0LogY
  have hBridge39 : (q11EdgeS000G009082E0LogY ^ 2) = N3.frac (23056451282829927437721) (898074862986224294876569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 898074862986224294876569 - (23056451282829927437721 : Int) * 1) * (898074862986224294876569 : Int) = (875018411703394367438848 : Int) * 1 * 898074862986224294876569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G009082E0LogY ^ 2)) = N3.frac (875018411703394367438848) (898074862986224294876569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (497200451777660835729448052652496807308381019757142604698742714059536551796088253666066017815681674849434643311242296642644311209546931977498077740842053547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (898074862986224294876569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (484435727513923692549512362371069933509085476970210441418333112403567731669765663954792526433138063216273818024073333099754317896855187860832006951690829824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (875018411703394367438848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (22811351460853040366035215276943053321444435958134208829945878626870604044966704891597151344691873518499375337647292097547361083644927538464067669 : Int) * 898074862986224294876569 * (484435727513923692549512362371069933509085476970210441418333112403567731669765663954792526433138063216273818024073333099754317896855187860832006951690829824 : Int) = (22811351460853040366035215276943053321444435958134208829945878626870604044966704891597151344691873518499375337647292097547361083644927538464067669 : Int) * 497200451777660835729448052652496807308381019757142604698742714059536551796088253666066017815681674849434643311242296642644311209546931977498077740842053547 * (875018411703394367438848 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G009082E0LogY) * q11EdgeS000G009082E0LogP6) / ((1 : Rat) - (q11EdgeS000G009082E0LogY ^ 2))) = N3.frac (22811351460853040366035215276943053321444435958134208829945878626870604044966704891597151344691873518499375337647292097547361083644927538464067669) (484435727513923692549512362371069933509085476970210441418333112403567731669765663954792526433138063216273818024073333099754317896855187860832006951690829824) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (484435727513923692549512362371069933509085476970210441418333112403567731669765663954792526433138063216273818024073333099754317896855187860832006951690829824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (242217863756961846274756181185534966754542738485105220709166556201783865834882831977396263216569031608136909012036666549877158948427593930416003475845414912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (22811351460853040366035215276943053321444435958134208829945878626870604044966704891597151344691873518499375337647292097547361083644927538464067669 : Int) * (242217863756961846274756181185534966754542738485105220709166556201783865834882831977396263216569031608136909012036666549877158948427593930416003475845414912 : Int) = (22811351460853040366035215276943053321444435958134208829945878626870604044966704891597151344691873518499375337647292097547361083644927538464067669 : Int) * 1 * 484435727513923692549512362371069933509085476970210441418333112403567731669765663954792526433138063216273818024073333099754317896855187860832006951690829824 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G009082E0LogY) * q11EdgeS000G009082E0LogP6) / ((1 : Rat) - (q11EdgeS000G009082E0LogY ^ 2)))) = N3.frac (22811351460853040366035215276943053321444435958134208829945878626870604044966704891597151344691873518499375337647292097547361083644927538464067669) (242217863756961846274756181185534966754542738485105220709166556201783865834882831977396263216569031608136909012036666549877158948427593930416003475845414912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G009082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G009082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G009082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G009082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((795824609399 : Int) * 549755813888 - (397912304699 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G009082E0LogUp - q11EdgeS000G009082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795824609398 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (397912304699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (795824609398 : Int) = (1 : Int) * 1099511627776 * (397912304699 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G009082E0LogUp - q11EdgeS000G009082E0LogDown) / q11EdgeS000G009082E0LogDown) = N3.frac (1) (795824609398) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (213147235073358995923798307592196234318259052683218780871830791260454122713381766502062619747752773010550953931819900588528904938374755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (242217863756961846274756181185534966754542738485105220709166556201783865834882831977396263216569031608136909012036666549877158948427593930416003475845414912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (13321982506632901545111589965204423171499850616680787139004160591098112620918555758756794476911296738447529995662016660243243742163517666172880191171497820160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-68898258738489314464113638889306926932499572985674678737506016027443635906575545625755061193277196487252683973055846399198169624489144 : Int) * 242217863756961846274756181185534966754542738485105220709166556201783865834882831977396263216569031608136909012036666549877158948427593930416003475845414912 - (22811351460853040366035215276943053321444435958134208829945878626870604044966704891597151344691873518499375337647292097547361083644927538464067669 : Int) * 213147235073358995923798307592196234318259052683218780871830791260454122713381766502062619747752773010550953931819900588528904938374755) * (13321982506632901545111589965204423171499850616680787139004160591098112620918555758756794476911296738447529995662016660243243742163517666172880191171497820160 : Int) = (-4306231782003369445051617631486713126826643057665082427006703883603310995902661037701879919322532007149014519147574919770814068847233101086304692159785140803 : Int) * 213147235073358995923798307592196234318259052683218780871830791260454122713381766502062619747752773010550953931819900588528904938374755 * 242217863756961846274756181185534966754542738485105220709166556201783865834882831977396263216569031608136909012036666549877158948427593930416003475845414912 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082E0LogY) * q11EdgeS000G009082E0LogP6) / ((1 : Rat) - (q11EdgeS000G009082E0LogY ^ 2))))) = N3.frac (-4306231782003369445051617631486713126826643057665082427006703883603310995902661037701879919322532007149014519147574919770814068847233101086304692159785140803) (13321982506632901545111589965204423171499850616680787139004160591098112620918555758756794476911296738447529995662016660243243742163517666172880191171497820160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G009082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (13321982506632901545111589965204423171499850616680787139004160591098112620918555758756794476911296738447529995662016660243243742163517666172880191171497820160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1270483256018915323744925495644037549161896764438704217815795954809008848277907920718841026011590646595719337049676576637577413765289084069526690594816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4306231782003369445051617631486713126826643057665082427006703883603310995902661037701879919322532007149014519147574919770814068847233101086304692159785140803 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 13321982506632901545111589965204423171499850616680787139004160591098112620918555758756794476911296738447529995662016660243243742163517666172880191171497820160) * (1270483256018915323744925495644037549161896764438704217815795954809008848277907920718841026011590646595719337049676576637577413765289084069526690594816000000000000000000000 : Int) = (2231221395475497856975256958879140747862468662998488254386530564361901786606982004722411905907717780868607769798866046393596957461831211618989448984940150168985063768624941 : Int) * 13321982506632901545111589965204423171499850616680787139004160591098112620918555758756794476911296738447529995662016660243243742163517666172880191171497820160 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082E0LogY) * q11EdgeS000G009082E0LogP6) / ((1 : Rat) - (q11EdgeS000G009082E0LogY ^ 2))))) + ((q11EdgeS000G009082E0LogK : Rat) * L2.lo)) = N3.frac (2231221395475497856975256958879140747862468662998488254386530564361901786606982004722411905907717780868607769798866046393596957461831211618989448984940150168985063768624941) (1270483256018915323744925495644037549161896764438704217815795954809008848277907920718841026011590646595719337049676576637577413765289084069526690594816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (213147235073358995923798307592196234318259052683218780871830791260454122713381766502062619747752773010550953931819900588528904938374755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (242217863756961846274756181185534966754542738485105220709166556201783865834882831977396263216569031608136909012036666549877158948427593930416003475845414912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13321982506632901545111589965204423171499850616680787139004160591098112620918555758756794476911296738447529995662016660243243742163517666172880191171497820160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-68898258738489314464113638889306926932499572985674678737506016027443635906575545625755061193277196487252683973055846399198169624489144 : Int) * 242217863756961846274756181185534966754542738485105220709166556201783865834882831977396263216569031608136909012036666549877158948427593930416003475845414912 + (22811351460853040366035215276943053321444435958134208829945878626870604044966704891597151344691873518499375337647292097547361083644927538464067669 : Int) * 213147235073358995923798307592196234318259052683218780871830791260454122713381766502062619747752773010550953931819900588528904938374755) * (13321982506632901545111589965204423171499850616680787139004160591098112620918555758756794476911296738447529995662016660243243742163517666172880191171497820160 : Int) = (-4306231779494120784357783191222839446362907192306194471611940912309264346946894592755542381246845359232908432112643632629611938117023381885362662928737697213 : Int) * 213147235073358995923798307592196234318259052683218780871830791260454122713381766502062619747752773010550953931819900588528904938374755 * 242217863756961846274756181185534966754542738485105220709166556201783865834882831977396263216569031608136909012036666549877158948427593930416003475845414912 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082E0LogY) * q11EdgeS000G009082E0LogP6) / ((1 : Rat) - (q11EdgeS000G009082E0LogY ^ 2))))) = N3.frac (-4306231779494120784357783191222839446362907192306194471611940912309264346946894592755542381246845359232908432112643632629611938117023381885362662928737697213) (13321982506632901545111589965204423171499850616680787139004160591098112620918555758756794476911296738447529995662016660243243742163517666172880191171497820160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13321982506632901545111589965204423171499850616680787139004160591098112620918555758756794476911296738447529995662016660243243742163517666172880191171497820160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795824609398 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1903140358090414506444512852172060453071407230954398162714880084442587517274079394108113496701613819778218570808859522891891963166216809453268598738785402880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4306231779494120784357783191222839446362907192306194471611940912309264346946894592755542381246845359232908432112643632629611938117023381885362662928737697213 : Int) * 795824609398 + (1 : Int) * 13321982506632901545111589965204423171499850616680787139004160591098112620918555758756794476911296738447529995662016660243243742163517666172880191171497820160) * (1903140358090414506444512852172060453071407230954398162714880084442587517274079394108113496701613819778218570808859522891891963166216809453268598738785402880 : Int) = (-615175968496768705281811244987138406357584602770373837529724481123409999301352084809551356096647283760820239547001654463616349463471055405439368256779311899 : Int) * 13321982506632901545111589965204423171499850616680787139004160591098112620918555758756794476911296738447529995662016660243243742163517666172880191171497820160 * 795824609398 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082E0LogY) * q11EdgeS000G009082E0LogP6) / ((1 : Rat) - (q11EdgeS000G009082E0LogY ^ 2))))) + ((q11EdgeS000G009082E0LogUp - q11EdgeS000G009082E0LogDown) / q11EdgeS000G009082E0LogDown)) = N3.frac (-615175968496768705281811244987138406357584602770373837529724481123409999301352084809551356096647283760820239547001654463616349463471055405439368256779311899) (1903140358090414506444512852172060453071407230954398162714880084442587517274079394108113496701613819778218570808859522891891963166216809453268598738785402880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G009082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1903140358090414506444512852172060453071407230954398162714880084442587517274079394108113496701613819778218570808859522891891963166216809453268598738785402880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (181497608002702189106417927949148221308842394919814888259399422115572692611129702959834432287370092370817048149953796662511059109327012009932384370688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-615175968496768705281811244987138406357584602770373837529724481123409999301352084809551356096647283760820239547001654463616349463471055405439368256779311899 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1903140358090414506444512852172060453071407230954398162714880084442587517274079394108113496701613819778218570808859522891891963166216809453268598738785402880) * (181497608002702189106417927949148221308842394919814888259399422115572692611129702959834432287370092370817048149953796662511059109327012009932384370688000000000000000000000 : Int) = (318745913673770699049755849473587879116402285656126663100777200946166701182532127266562225219177075604307390403685636021381997316427135587077735494574772147375589954321877 : Int) * 1903140358090414506444512852172060453071407230954398162714880084442587517274079394108113496701613819778218570808859522891891963166216809453268598738785402880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082E0LogY) * q11EdgeS000G009082E0LogP6) / ((1 : Rat) - (q11EdgeS000G009082E0LogY ^ 2))))) + ((q11EdgeS000G009082E0LogUp - q11EdgeS000G009082E0LogDown) / q11EdgeS000G009082E0LogDown)) + ((q11EdgeS000G009082E0LogK : Rat) * L2.hi)) = N3.frac (318745913673770699049755849473587879116402285656126663100777200946166701182532127266562225219177075604307390403685636021381997316427135587077735494574772147375589954321877) (181497608002702189106417927949148221308842394919814888259399422115572692611129702959834432287370092370817048149953796662511059109327012009932384370688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1270483256018915323744925495644037549161896764438704217815795954809008848277907920718841026011590646595719337049676576637577413765289084069526690594816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1930961196730 : Int) * 1270483256018915323744925495644037549161896764438704217815795954809008848277907920718841026011590646595719337049676576637577413765289084069526690594816000000000000000000000 ≤ (2231221395475497856975256958879140747862468662998488254386530564361901786606982004722411905907717780868607769798866046393596957461831211618989448984940150168985063768624941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 191181191827694279576392115760527453982998443663049515233843895417301767079604247395194282716688585786588905655282710298079767658576369958516528086968934071969916141961216 rfl
  have hInt115 : (2231221395475497856975256958879140747862468662998488254386530564361901786606982004722411905907717780868607769798866046393596957461831211618989448984940150168985063768624941 : Int) * 1099511627776 < ((1930961196730 : Int)+1) * 1270483256018915323744925495644037549161896764438704217815795954809008848277907920718841026011590646595719337049676576637577413765289084069526690594816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1079302064191221044168533379883510095178898320775654702581952059391707081198303673323646743294902060809130431394393866339497646106712714111010162507847065928030083858038783 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082E0LogY) * q11EdgeS000G009082E0LogP6) / ((1 : Rat) - (q11EdgeS000G009082E0LogY ^ 2))))) + ((q11EdgeS000G009082E0LogK : Rat) * L2.lo))) = N3.frac (1930961196730) 1099511627776 := root129_rdn_cert (1930961196730 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (181497608002702189106417927949148221308842394919814888259399422115572692611129702959834432287370092370817048149953796662511059109327012009932384370688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1930961196939 : Int)-1) * 181497608002702189106417927949148221308842394919814888259399422115572692611129702959834432287370092370817048149953796662511059109327012009932384370688000000000000000000000 < (318745913673770699049755849473587879116402285656126663100777200946166701182532127266562225219177075604307390403685636021381997316427135587077735494574772147375589954321877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114250932688883659733148670162965825050516366408064185717042270919523540587528998404238024338928263172353698819755880078708283490760275815895778151897877124760466517655551 rfl
  have hInt119 : (318745913673770699049755849473587879116402285656126663100777200946166701182532127266562225219177075604307390403685636021381997316427135587077735494574772147375589954321877 : Int) * 1099511627776 ≤ (1930961196939 : Int) * 181497608002702189106417927949148221308842394919814888259399422115572692611129702959834432287370092370817048149953796662511059109327012009932384370688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67246675313818529373269257786182396258326028511750702542357151196049152023600704555596407948441829198463349330197916583802775618566736194036606218790122875239533482344448 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082E0LogY) * q11EdgeS000G009082E0LogP6) / ((1 : Rat) - (q11EdgeS000G009082E0LogY ^ 2))))) + ((q11EdgeS000G009082E0LogUp - q11EdgeS000G009082E0LogDown) / q11EdgeS000G009082E0LogDown)) + ((q11EdgeS000G009082E0LogK : Rat) * L2.hi))) = N3.frac (1930961196939) 1099511627776 := root129_rup_cert (1930961196939 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G009082E0LogPositive.lo = N3.frac (965480598365) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G009082E0LogPositive.hi = N3.frac (1930961196939) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1930961196730 : Int) * 549755813888 = (965480598365 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082E0LogY) * q11EdgeS000G009082E0LogP6) / ((1 : Rat) - (q11EdgeS000G009082E0LogY ^ 2))))) + ((q11EdgeS000G009082E0LogK : Rat) * L2.lo))) = q11EdgeS000G009082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1930961196939 : Int) * 1099511627776 = (1930961196939 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G009082E0LogY * q11EdgeS000G009082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082E0LogY) * q11EdgeS000G009082E0LogP6) / ((1 : Rat) - (q11EdgeS000G009082E0LogY ^ 2))))) + ((q11EdgeS000G009082E0LogUp - q11EdgeS000G009082E0LogDown) / q11EdgeS000G009082E0LogDown)) + ((q11EdgeS000G009082E0LogK : Rat) * L2.hi))) = q11EdgeS000G009082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G009082E0LogValue : QI := ⟨((965480598365 : Rat) / 549755813888), ((1930961196939 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G009082E0LogValue_exact : logI q11EdgeS000G009082E0LogArgument = q11EdgeS000G009082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G009082E0LogArgument q11EdgeS000G009082E0LogK q11EdgeS000G009082E0LogPositive q11EdgeS000G009082E0LogValue q11EdgeS000G009082E0LogK_exact q11EdgeS000G009082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082E0LogArgument = N3.frac (9048439074901166433904917604612202087506321) (1562665922017164178753632733461558025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562665922017164178753632733461558025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562665922017164178753632733461558024999999 rfl
  have hInt7 : (0 : Int) * 1562665922017164178753632733461558025000000 < (9048439074901166433904917604612202087506321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9048439074901166433904917604612202087506320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G009082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G009082E0LogPositive.lo = N3.frac (965480598365) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G009082E0LogPositive.hi = N3.frac (1930961196939) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G009082E0LogValue.lo = N3.frac (965480598365) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G009082E0LogValue.hi = N3.frac (1930961196939) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (965480598365 : Int) * 549755813888 = (965480598365 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G009082E0LogPositive.lo = q11EdgeS000G009082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1930961196939 : Int) * 1099511627776 = (1930961196939 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G009082E0LogPositive.hi = q11EdgeS000G009082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G009082E0AtanMagnitude : Rat := ((3007990031669836222889 : Rat) / 20857715025000000000)
def q11EdgeS000G009082E0AtanReduced : Rat := ((20857715025000000000 : Rat) / 3007990031669836222889)
def q11EdgeS000G009082E0AtanRatio : Rat := ((20857715025000000000 : Rat) / 3007990031669836222889)
def q11EdgeS000G009082E0AtanDown : Rat := ((7624127725 : Rat) / 1099511627776)
def q11EdgeS000G009082E0AtanUp : Rat := ((3812063863 : Rat) / 549755813888)
def q11EdgeS000G009082E0AtanIndex : Nat := 0
theorem q11EdgeS000G009082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G009082E0AtanArgument = q11EdgeS000G009082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G009082E0AtanArgument = N3.frac (3007990031669836222889) (20857715025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (20857715025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20857715024999999999 rfl
  have hInt5 : (0 : Int) * 20857715025000000000 ≤ (3007990031669836222889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007990031669836222889 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G009082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G009082E0AtanMagnitude = N3.frac (3007990031669836222889) (20857715025000000000) := rfl
  have hInt8 : (20857715025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20857715025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007990031669836222889 : Int) * 20857715025000000000 = (3007990031669836222889 : Int) * 20857715025000000000 := rfl
  have hBridge11 : q11EdgeS000G009082E0AtanArgument = q11EdgeS000G009082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G009082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G009082E0AtanMagnitude = q11EdgeS000G009082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G009082E0AtanMagnitude = N3.frac (3007990031669836222889) (20857715025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (20857715025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20857715024999999999 rfl
  have hInt5 : (1 : Int) * 20857715025000000000 < (3007990031669836222889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2987132316644836222888 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G009082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (20857715025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3007990031669836222889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007990031669836222889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 20857715025000000000 * (3007990031669836222889 : Int) = (20857715025000000000 : Int) * 1 * (3007990031669836222889 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G009082E0AtanMagnitude) = N3.frac (20857715025000000000) (3007990031669836222889) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G009082E0AtanReduced = N3.frac (20857715025000000000) (3007990031669836222889) := rfl
  have hInt14 : (3007990031669836222889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3007990031669836222889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (20857715025000000000 : Int) * 3007990031669836222889 = (20857715025000000000 : Int) * 3007990031669836222889 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G009082E0AtanMagnitude) = q11EdgeS000G009082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G009082E0AtanIndex_exact : atIdx q11EdgeS000G009082E0AtanReduced = q11EdgeS000G009082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G009082E0AtanReduced = N3.frac (20857715025000000000) (3007990031669836222889) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3007990031669836222889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3007990031669836222888 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (20857715025000000000 : Int) * 8 < (1 : Int) * 3007990031669836222889 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2841128311469836222888 rfl
  have hBridge13 : q11EdgeS000G009082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G009082E0AtanIndex]
theorem q11EdgeS000G009082E0AtanRatio_exact : (q11EdgeS000G009082E0AtanReduced - (q11EdgeS000G009082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G009082E0AtanReduced * ((q11EdgeS000G009082E0AtanIndex : Rat) / 4)) = q11EdgeS000G009082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G009082E0AtanReduced = N3.frac (20857715025000000000) (3007990031669836222889) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G009082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G009082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G009082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G009082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3007990031669836222889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3007990031669836222889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((20857715025000000000 : Int) * 1 - (0 : Int) * 3007990031669836222889) * (3007990031669836222889 : Int) = (20857715025000000000 : Int) * 3007990031669836222889 * 1 := rfl
  have hBridge16 : (q11EdgeS000G009082E0AtanReduced - ((q11EdgeS000G009082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (20857715025000000000) (3007990031669836222889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3007990031669836222889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20857715025000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3007990031669836222889 * 1 := rfl
  have hBridge22 : (q11EdgeS000G009082E0AtanReduced * ((q11EdgeS000G009082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G009082E0AtanReduced * ((q11EdgeS000G009082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3007990031669836222889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3007990031669836222889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (20857715025000000000 : Int) * 1 * (3007990031669836222889 : Int) = (20857715025000000000 : Int) * 3007990031669836222889 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G009082E0AtanReduced - ((q11EdgeS000G009082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G009082E0AtanReduced * ((q11EdgeS000G009082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (20857715025000000000) (3007990031669836222889) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G009082E0AtanRatio = N3.frac (20857715025000000000) (3007990031669836222889) := rfl
  have hInt35 : (3007990031669836222889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3007990031669836222889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (20857715025000000000 : Int) * 3007990031669836222889 = (20857715025000000000 : Int) * 3007990031669836222889 := rfl
  have hBridge38 : ((q11EdgeS000G009082E0AtanReduced - ((q11EdgeS000G009082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G009082E0AtanReduced * ((q11EdgeS000G009082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G009082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G009082E0AtanDown_exact : rdn q11EdgeS000G009082E0AtanRatio = q11EdgeS000G009082E0AtanDown := by
  have hBridge1 : q11EdgeS000G009082E0AtanRatio = N3.frac (20857715025000000000) (3007990031669836222889) := rfl
  have hInt2 : 0 < (3007990031669836222889 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (7624127725 : Int) * 3007990031669836222889 ≤ (20857715025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1848056141262695502475 rfl
  have hInt4 : (20857715025000000000 : Int) * 1099511627776 < ((7624127725 : Int)+1) * 3007990031669836222889 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1159933890407140720413 rfl
  have hBridge5 : (rdn q11EdgeS000G009082E0AtanRatio) = N3.frac (7624127725) 1099511627776 := root129_rdn_cert (7624127725 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G009082E0AtanDown = N3.frac (7624127725) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7624127725 : Int) * 1099511627776 = (7624127725 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G009082E0AtanRatio) = q11EdgeS000G009082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G009082E0AtanUp_exact : rup q11EdgeS000G009082E0AtanRatio = q11EdgeS000G009082E0AtanUp := by
  have hBridge1 : q11EdgeS000G009082E0AtanRatio = N3.frac (20857715025000000000) (3007990031669836222889) := rfl
  have hInt2 : 0 < (3007990031669836222889 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((7624127726 : Int)-1) * 3007990031669836222889 < (20857715025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1848056141262695502474 rfl
  have hInt4 : (20857715025000000000 : Int) * 1099511627776 ≤ (7624127726 : Int) * 3007990031669836222889 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1159933890407140720414 rfl
  have hBridge5 : (rup q11EdgeS000G009082E0AtanRatio) = N3.frac (7624127726) 1099511627776 := root129_rup_cert (7624127726 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G009082E0AtanUp = N3.frac (3812063863) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7624127726 : Int) * 549755813888 = (3812063863 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G009082E0AtanRatio) = q11EdgeS000G009082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G009082E0AtanH0 : Rat := ((1789470485564202031656361575581885893672103889025524640702207003354529849426155819345785400010573674048655924201555804965193 : Rat) / (693 * 2 ^ 400))
def q11EdgeS000G009082E0AtanH1 : Rat := ((493398771276767458614675039791128967032167030386587684907696875178465001378825200353086278293382431 : Rat) / (693 * 2 ^ 320))
def q11EdgeS000G009082E0AtanH2 : Rat := ((1224382965640577820138138822606146034867115236779708915514623490293810132893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G009082E0AtanH3 : Rat := ((144683251393706916762845730568668224555686019293999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G009082E0AtanH4 : Rat := ((13297660869848816898687311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G009082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G009082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G009082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G009082E0AtanP1 : Rat := ((58127323567113675625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G009082E0AtanP2 : Rat := ((3378785745075928923161124830897719140625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G009082E0AtanP3 : Rat := ((196399772267979783080993180414065797410253867143760009765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G009082E0AtanP4 : Rat := ((11416193111128300151425783034977905969498003867390102182397798092944488525390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G009082E0AtanP5 : Rat := ((663592750875208834239649790835400939512726813682675745895307648641317757981538827266788482666015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G009082E0AtanP6 : Rat := ((38572870546914320667246200473890935238986400287334512359999256516670815524982486422072486529527780251562595367431640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G009082E0AtanH6_exact : hsum (-q11EdgeS000G009082E0AtanDown ^ 2) 6 0 = q11EdgeS000G009082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G009082E0AtanDown = N3.frac (7624127725) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7624127725 : Int) * (7624127725 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (58127323567113675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanDown) = N3.frac (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082E0AtanDown ^ 2) = (q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanDown) := pow_two q11EdgeS000G009082E0AtanDown
  have hBridge8 : (q11EdgeS000G009082E0AtanDown ^ 2) = N3.frac (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082E0AtanDown ^ 2)) = N3.frac (-58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G009082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G009082E0AtanH5_exact : hsum (-q11EdgeS000G009082E0AtanDown ^ 2) 5 1 = q11EdgeS000G009082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G009082E0AtanDown = N3.frac (7624127725) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7624127725 : Int) * (7624127725 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (58127323567113675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanDown) = N3.frac (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082E0AtanDown ^ 2) = (q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanDown) := pow_two q11EdgeS000G009082E0AtanDown
  have hBridge8 : (q11EdgeS000G009082E0AtanDown ^ 2) = N3.frac (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082E0AtanDown ^ 2)) = N3.frac (-58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-58127323567113675625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G009082E0AtanDown ^ 2)) * q11EdgeS000G009082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G009082E0AtanDown ^ 2)) * q11EdgeS000G009082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G009082E0AtanDown ^ 2)) * q11EdgeS000G009082E0AtanH6)) = q11EdgeS000G009082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082E0AtanDown ^ 2) 5 0 q11EdgeS000G009082E0AtanH6 q11EdgeS000G009082E0AtanH5 q11EdgeS000G009082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7b5803e51a33d4c7 : q11EdgeS000G009082E0AtanH4 = N3.frac (13297660869848816898687311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G009082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082E0AtanH4_exact : hsum (-q11EdgeS000G009082E0AtanDown ^ 2) 4 2 = q11EdgeS000G009082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G009082E0AtanDown = N3.frac (7624127725) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7624127725 : Int) * (7624127725 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (58127323567113675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanDown) = N3.frac (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082E0AtanDown ^ 2) = (q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanDown) := pow_two q11EdgeS000G009082E0AtanDown
  have hBridge8 : (q11EdgeS000G009082E0AtanDown ^ 2) = N3.frac (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082E0AtanDown ^ 2)) = N3.frac (-58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082E0AtanH4 = N3.frac (13297660869848816898687311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7b5803e51a33d4c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-58127323567113675625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-58127323567113675625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G009082E0AtanDown ^ 2)) * q11EdgeS000G009082E0AtanH5) = N3.frac (-58127323567113675625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-58127323567113675625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297660869848816898687311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G009082E0AtanDown ^ 2)) * q11EdgeS000G009082E0AtanH5)) = N3.frac (13297660869848816898687311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297660869848816898687311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297660869848816898687311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G009082E0AtanDown ^ 2)) * q11EdgeS000G009082E0AtanH5)) = q11EdgeS000G009082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082E0AtanDown ^ 2) 4 1 q11EdgeS000G009082E0AtanH5 q11EdgeS000G009082E0AtanH4 q11EdgeS000G009082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ab99cb9168c635d1 : q11EdgeS000G009082E0AtanH3 = N3.frac (144683251393706916762845730568668224555686019293999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G009082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082E0AtanH3_exact : hsum (-q11EdgeS000G009082E0AtanDown ^ 2) 3 3 = q11EdgeS000G009082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G009082E0AtanDown = N3.frac (7624127725) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7624127725 : Int) * (7624127725 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (58127323567113675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanDown) = N3.frac (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082E0AtanDown ^ 2) = (q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanDown) := pow_two q11EdgeS000G009082E0AtanDown
  have hBridge8 : (q11EdgeS000G009082E0AtanDown ^ 2) = N3.frac (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082E0AtanDown ^ 2)) = N3.frac (-58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082E0AtanH3 = N3.frac (144683251393706916762845730568668224555686019293999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ab99cb9168c635d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082E0AtanH4 = N3.frac (13297660869848816898687311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7b5803e51a33d4c7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-58127323567113675625 : Int) * (13297660869848816898687311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-772957436067448474152552891970627178757494375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082E0AtanDown ^ 2)) * q11EdgeS000G009082E0AtanH4) = N3.frac (-772957436067448474152552891970627178757494375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-772957436067448474152552891970627178757494375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144683251393706916762845730568668224555686019293999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G009082E0AtanDown ^ 2)) * q11EdgeS000G009082E0AtanH4)) = N3.frac (144683251393706916762845730568668224555686019293999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144683251393706916762845730568668224555686019293999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144683251393706916762845730568668224555686019293999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G009082E0AtanDown ^ 2)) * q11EdgeS000G009082E0AtanH4)) = q11EdgeS000G009082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082E0AtanDown ^ 2) 3 2 q11EdgeS000G009082E0AtanH4 q11EdgeS000G009082E0AtanH3 q11EdgeS000G009082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1acc4e806093f59d : q11EdgeS000G009082E0AtanH2 = N3.frac (1224382965640577820138138822606146034867115236779708915514623490293810132893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G009082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082E0AtanH2_exact : hsum (-q11EdgeS000G009082E0AtanDown ^ 2) 2 4 = q11EdgeS000G009082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G009082E0AtanDown = N3.frac (7624127725) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7624127725 : Int) * (7624127725 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (58127323567113675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanDown) = N3.frac (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082E0AtanDown ^ 2) = (q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanDown) := pow_two q11EdgeS000G009082E0AtanDown
  have hBridge8 : (q11EdgeS000G009082E0AtanDown ^ 2) = N3.frac (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082E0AtanDown ^ 2)) = N3.frac (-58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082E0AtanH2 = N3.frac (1224382965640577820138138822606146034867115236779708915514623490293810132893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1acc4e806093f59d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082E0AtanH3 = N3.frac (144683251393706916762845730568668224555686019293999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ab99cb9168c635d1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-58127323567113675625 : Int) * (144683251393706916762845730568668224555686019293999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-8410050168504052617269081739299320266220751019004492729921440395074375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082E0AtanDown ^ 2)) * q11EdgeS000G009082E0AtanH3) = N3.frac (-8410050168504052617269081739299320266220751019004492729921440395074375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-8410050168504052617269081739299320266220751019004492729921440395074375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224382965640577820138138822606146034867115236779708915514623490293810132893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G009082E0AtanDown ^ 2)) * q11EdgeS000G009082E0AtanH3)) = N3.frac (1224382965640577820138138822606146034867115236779708915514623490293810132893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224382965640577820138138822606146034867115236779708915514623490293810132893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224382965640577820138138822606146034867115236779708915514623490293810132893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G009082E0AtanDown ^ 2)) * q11EdgeS000G009082E0AtanH3)) = q11EdgeS000G009082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082E0AtanDown ^ 2) 2 3 q11EdgeS000G009082E0AtanH3 q11EdgeS000G009082E0AtanH2 q11EdgeS000G009082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_634f6ad4d27367c3 : q11EdgeS000G009082E0AtanH1 = N3.frac (493398771276767458614675039791128967032167030386587684907696875178465001378825200353086278293382431) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G009082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082E0AtanH1_exact : hsum (-q11EdgeS000G009082E0AtanDown ^ 2) 1 5 = q11EdgeS000G009082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G009082E0AtanDown = N3.frac (7624127725) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7624127725 : Int) * (7624127725 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (58127323567113675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanDown) = N3.frac (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082E0AtanDown ^ 2) = (q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanDown) := pow_two q11EdgeS000G009082E0AtanDown
  have hBridge8 : (q11EdgeS000G009082E0AtanDown ^ 2) = N3.frac (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082E0AtanDown ^ 2)) = N3.frac (-58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082E0AtanH1 = N3.frac (493398771276767458614675039791128967032167030386587684907696875178465001378825200353086278293382431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_634f6ad4d27367c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082E0AtanH2 = N3.frac (1224382965640577820138138822606146034867115236779708915514623490293810132893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1acc4e806093f59d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-58127323567113675625 : Int) * (1224382965640577820138138822606146034867115236779708915514623490293810132893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-14234020962770418574974334037571441057714277799104950069736228467755276502766702217963788966625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082E0AtanDown ^ 2)) * q11EdgeS000G009082E0AtanH2) = N3.frac (-14234020962770418574974334037571441057714277799104950069736228467755276502766702217963788966625) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-14234020962770418574974334037571441057714277799104950069736228467755276502766702217963788966625 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493398771276767458614675039791128967032167030386587684907696875178465001378825200353086278293382431 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G009082E0AtanDown ^ 2)) * q11EdgeS000G009082E0AtanH2)) = N3.frac (493398771276767458614675039791128967032167030386587684907696875178465001378825200353086278293382431) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493398771276767458614675039791128967032167030386587684907696875178465001378825200353086278293382431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493398771276767458614675039791128967032167030386587684907696875178465001378825200353086278293382431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G009082E0AtanDown ^ 2)) * q11EdgeS000G009082E0AtanH2)) = q11EdgeS000G009082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082E0AtanDown ^ 2) 1 4 q11EdgeS000G009082E0AtanH2 q11EdgeS000G009082E0AtanH1 q11EdgeS000G009082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4aa4bb2f5d958ec6 : q11EdgeS000G009082E0AtanH0 = N3.frac (1789470485564202031656361575581885893672103889025524640702207003354529849426155819345785400010573674048655924201555804965193) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G009082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082E0AtanH0_exact : hsum (-q11EdgeS000G009082E0AtanDown ^ 2) 0 6 = q11EdgeS000G009082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G009082E0AtanDown = N3.frac (7624127725) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7624127725 : Int) * (7624127725 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (58127323567113675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanDown) = N3.frac (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082E0AtanDown ^ 2) = (q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanDown) := pow_two q11EdgeS000G009082E0AtanDown
  have hBridge8 : (q11EdgeS000G009082E0AtanDown ^ 2) = N3.frac (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082E0AtanDown ^ 2)) = N3.frac (-58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082E0AtanH0 = N3.frac (1789470485564202031656361575581885893672103889025524640702207003354529849426155819345785400010573674048655924201555804965193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4aa4bb2f5d958ec6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082E0AtanH1 = N3.frac (493398771276767458614675039791128967032167030386587684907696875178465001378825200353086278293382431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_634f6ad4d27367c3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-58127323567113675625 : Int) * (493398771276767458614675039791128967032167030386587684907696875178465001378825200353086278293382431 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-28679950025620975190410616201335238382225405127253689439930728138952631515128532558829812561843136424973975558207944375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082E0AtanDown ^ 2)) * q11EdgeS000G009082E0AtanH1) = N3.frac (-28679950025620975190410616201335238382225405127253689439930728138952631515128532558829812561843136424973975558207944375) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-28679950025620975190410616201335238382225405127253689439930728138952631515128532558829812561843136424973975558207944375 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789470485564202031656361575581885893672103889025524640702207003354529849426155819345785400010573674048655924201555804965193 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G009082E0AtanDown ^ 2)) * q11EdgeS000G009082E0AtanH1)) = N3.frac (1789470485564202031656361575581885893672103889025524640702207003354529849426155819345785400010573674048655924201555804965193) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789470485564202031656361575581885893672103889025524640702207003354529849426155819345785400010573674048655924201555804965193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789470485564202031656361575581885893672103889025524640702207003354529849426155819345785400010573674048655924201555804965193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G009082E0AtanDown ^ 2)) * q11EdgeS000G009082E0AtanH1)) = q11EdgeS000G009082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082E0AtanDown ^ 2) 0 5 q11EdgeS000G009082E0AtanH1 q11EdgeS000G009082E0AtanH0 q11EdgeS000G009082E0AtanH1_exact hBridge33
theorem q11EdgeS000G009082E0AtanP0_exact : (q11EdgeS000G009082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G009082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G009082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G009082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dfd36df2cb5c4d32 : q11EdgeS000G009082E0AtanP1 = N3.frac (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G009082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082E0AtanP1_exact : (q11EdgeS000G009082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G009082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G009082E0AtanP1 = N3.frac (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dfd36df2cb5c4d32
  have hBridge2 : q11EdgeS000G009082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G009082E0AtanDown = N3.frac (7624127725) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7624127725 : Int) * (7624127725 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (58127323567113675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanDown) = N3.frac (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082E0AtanDown ^ 2) = (q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanDown) := pow_two q11EdgeS000G009082E0AtanDown
  have hBridge10 : (q11EdgeS000G009082E0AtanDown ^ 2) = N3.frac (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (58127323567113675625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (58127323567113675625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082E0AtanP0 * (q11EdgeS000G009082E0AtanDown ^ 2)) = N3.frac (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58127323567113675625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (58127323567113675625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082E0AtanP0 * (q11EdgeS000G009082E0AtanDown ^ 2)) = q11EdgeS000G009082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082E0AtanDown ^ 2) 0 q11EdgeS000G009082E0AtanP0 q11EdgeS000G009082E0AtanP1 q11EdgeS000G009082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fac8d85b84f8a203 : q11EdgeS000G009082E0AtanP2 = N3.frac (3378785745075928923161124830897719140625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G009082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082E0AtanP2_exact : (q11EdgeS000G009082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G009082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G009082E0AtanP2 = N3.frac (3378785745075928923161124830897719140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fac8d85b84f8a203
  have hBridge2 : q11EdgeS000G009082E0AtanP1 = N3.frac (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dfd36df2cb5c4d32
  have hBridge3 : q11EdgeS000G009082E0AtanDown = N3.frac (7624127725) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7624127725 : Int) * (7624127725 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (58127323567113675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanDown) = N3.frac (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082E0AtanDown ^ 2) = (q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanDown) := pow_two q11EdgeS000G009082E0AtanDown
  have hBridge10 : (q11EdgeS000G009082E0AtanDown ^ 2) = N3.frac (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58127323567113675625 : Int) * (58127323567113675625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3378785745075928923161124830897719140625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082E0AtanP1 * (q11EdgeS000G009082E0AtanDown ^ 2)) = N3.frac (3378785745075928923161124830897719140625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3378785745075928923161124830897719140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3378785745075928923161124830897719140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082E0AtanP1 * (q11EdgeS000G009082E0AtanDown ^ 2)) = q11EdgeS000G009082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082E0AtanDown ^ 2) 1 q11EdgeS000G009082E0AtanP1 q11EdgeS000G009082E0AtanP2 q11EdgeS000G009082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f4fb520d87f59f2f : q11EdgeS000G009082E0AtanP3 = N3.frac (196399772267979783080993180414065797410253867143760009765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G009082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082E0AtanP3_exact : (q11EdgeS000G009082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G009082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G009082E0AtanP3 = N3.frac (196399772267979783080993180414065797410253867143760009765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f4fb520d87f59f2f
  have hBridge2 : q11EdgeS000G009082E0AtanP2 = N3.frac (3378785745075928923161124830897719140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fac8d85b84f8a203
  have hBridge3 : q11EdgeS000G009082E0AtanDown = N3.frac (7624127725) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7624127725 : Int) * (7624127725 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (58127323567113675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanDown) = N3.frac (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082E0AtanDown ^ 2) = (q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanDown) := pow_two q11EdgeS000G009082E0AtanDown
  have hBridge10 : (q11EdgeS000G009082E0AtanDown ^ 2) = N3.frac (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3378785745075928923161124830897719140625 : Int) * (58127323567113675625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (196399772267979783080993180414065797410253867143760009765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082E0AtanP2 * (q11EdgeS000G009082E0AtanDown ^ 2)) = N3.frac (196399772267979783080993180414065797410253867143760009765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (196399772267979783080993180414065797410253867143760009765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (196399772267979783080993180414065797410253867143760009765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082E0AtanP2 * (q11EdgeS000G009082E0AtanDown ^ 2)) = q11EdgeS000G009082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082E0AtanDown ^ 2) 2 q11EdgeS000G009082E0AtanP2 q11EdgeS000G009082E0AtanP3 q11EdgeS000G009082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7f63e59bd704f1a7 : q11EdgeS000G009082E0AtanP4 = N3.frac (11416193111128300151425783034977905969498003867390102182397798092944488525390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G009082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082E0AtanP4_exact : (q11EdgeS000G009082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G009082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G009082E0AtanP4 = N3.frac (11416193111128300151425783034977905969498003867390102182397798092944488525390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7f63e59bd704f1a7
  have hBridge2 : q11EdgeS000G009082E0AtanP3 = N3.frac (196399772267979783080993180414065797410253867143760009765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f4fb520d87f59f2f
  have hBridge3 : q11EdgeS000G009082E0AtanDown = N3.frac (7624127725) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7624127725 : Int) * (7624127725 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (58127323567113675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanDown) = N3.frac (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082E0AtanDown ^ 2) = (q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanDown) := pow_two q11EdgeS000G009082E0AtanDown
  have hBridge10 : (q11EdgeS000G009082E0AtanDown ^ 2) = N3.frac (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (196399772267979783080993180414065797410253867143760009765625 : Int) * (58127323567113675625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11416193111128300151425783034977905969498003867390102182397798092944488525390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082E0AtanP3 * (q11EdgeS000G009082E0AtanDown ^ 2)) = N3.frac (11416193111128300151425783034977905969498003867390102182397798092944488525390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11416193111128300151425783034977905969498003867390102182397798092944488525390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11416193111128300151425783034977905969498003867390102182397798092944488525390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082E0AtanP3 * (q11EdgeS000G009082E0AtanDown ^ 2)) = q11EdgeS000G009082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082E0AtanDown ^ 2) 3 q11EdgeS000G009082E0AtanP3 q11EdgeS000G009082E0AtanP4 q11EdgeS000G009082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_586d91d10a825168 : q11EdgeS000G009082E0AtanP5 = N3.frac (663592750875208834239649790835400939512726813682675745895307648641317757981538827266788482666015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G009082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082E0AtanP5_exact : (q11EdgeS000G009082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G009082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G009082E0AtanP5 = N3.frac (663592750875208834239649790835400939512726813682675745895307648641317757981538827266788482666015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_586d91d10a825168
  have hBridge2 : q11EdgeS000G009082E0AtanP4 = N3.frac (11416193111128300151425783034977905969498003867390102182397798092944488525390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7f63e59bd704f1a7
  have hBridge3 : q11EdgeS000G009082E0AtanDown = N3.frac (7624127725) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7624127725 : Int) * (7624127725 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (58127323567113675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanDown) = N3.frac (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082E0AtanDown ^ 2) = (q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanDown) := pow_two q11EdgeS000G009082E0AtanDown
  have hBridge10 : (q11EdgeS000G009082E0AtanDown ^ 2) = N3.frac (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11416193111128300151425783034977905969498003867390102182397798092944488525390625 : Int) * (58127323567113675625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (663592750875208834239649790835400939512726813682675745895307648641317757981538827266788482666015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082E0AtanP4 * (q11EdgeS000G009082E0AtanDown ^ 2)) = N3.frac (663592750875208834239649790835400939512726813682675745895307648641317757981538827266788482666015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (663592750875208834239649790835400939512726813682675745895307648641317757981538827266788482666015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (663592750875208834239649790835400939512726813682675745895307648641317757981538827266788482666015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082E0AtanP4 * (q11EdgeS000G009082E0AtanDown ^ 2)) = q11EdgeS000G009082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082E0AtanDown ^ 2) 4 q11EdgeS000G009082E0AtanP4 q11EdgeS000G009082E0AtanP5 q11EdgeS000G009082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c540b8c7e93c6ad1 : q11EdgeS000G009082E0AtanP6 = N3.frac (38572870546914320667246200473890935238986400287334512359999256516670815524982486422072486529527780251562595367431640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G009082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082E0AtanP6_exact : (q11EdgeS000G009082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G009082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G009082E0AtanP6 = N3.frac (38572870546914320667246200473890935238986400287334512359999256516670815524982486422072486529527780251562595367431640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c540b8c7e93c6ad1
  have hBridge2 : q11EdgeS000G009082E0AtanP5 = N3.frac (663592750875208834239649790835400939512726813682675745895307648641317757981538827266788482666015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_586d91d10a825168
  have hBridge3 : q11EdgeS000G009082E0AtanDown = N3.frac (7624127725) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7624127725 : Int) * (7624127725 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (58127323567113675625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanDown) = N3.frac (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082E0AtanDown ^ 2) = (q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanDown) := pow_two q11EdgeS000G009082E0AtanDown
  have hBridge10 : (q11EdgeS000G009082E0AtanDown ^ 2) = N3.frac (58127323567113675625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (663592750875208834239649790835400939512726813682675745895307648641317757981538827266788482666015625 : Int) * (58127323567113675625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (38572870546914320667246200473890935238986400287334512359999256516670815524982486422072486529527780251562595367431640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082E0AtanP5 * (q11EdgeS000G009082E0AtanDown ^ 2)) = N3.frac (38572870546914320667246200473890935238986400287334512359999256516670815524982486422072486529527780251562595367431640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38572870546914320667246200473890935238986400287334512359999256516670815524982486422072486529527780251562595367431640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (38572870546914320667246200473890935238986400287334512359999256516670815524982486422072486529527780251562595367431640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082E0AtanP5 * (q11EdgeS000G009082E0AtanDown ^ 2)) = q11EdgeS000G009082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082E0AtanDown ^ 2) 5 q11EdgeS000G009082E0AtanP5 q11EdgeS000G009082E0AtanP6 q11EdgeS000G009082E0AtanP5_exact hBridge19
def q11EdgeS000G009082E0AtanSeries : QI := ⟨((214416256081437340490197423856155022582879168075004239538835356913898729208142095101661749455609855343016049587979472628953956388273243014453560816126301075775 : Rat) / (9009 * 2 ^ 520)), ((214416256109561173179994198276272937618703427486080827623489506934674575702867489634739578374431421654052903905921384013540736529011492895864165775630845052609 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G009082E0AtanShifted : QI := ⟨((214416256081437340490197423856155022582879168075004239538835356913898729208142095101661749455609855343016049587979472628953956388273243014453560816126301075775 : Rat) / (9009 * 2 ^ 520)), ((214416256109561173179994198276272937618703427486080827623489506934674575702867489634739578374431421654052903905921384013540736529011492895864165775630845052609 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G009082E0AtanPositive : QI := ⟨((4611826268044932068300883951720133129799630208694161111555479905606408866351116938642187462049129747132390439518845389235979107201652201695569450744329971531657093657122561807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4611826268047614166007145508318835519740035493590857895271739385755511405659456267197541029674833108142461927310358786605274507469639727397717095257863388478745592588262187249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G009082E0AtanValue : QI := ⟨((1719484820643 : Rat) / 1099511627776), ((1719484820645 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_95808b2adf3fb52e : q11EdgeS000G009082E0AtanSeries.lo = N3.frac (214416256081437340490197423856155022582879168075004239538835356913898729208142095101661749455609855343016049587979472628953956388273243014453560816126301075775) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6b200f3db2dd0f78 : q11EdgeS000G009082E0AtanSeries.hi = N3.frac (214416256109561173179994198276272937618703427486080827623489506934674575702867489634739578374431421654052903905921384013540736529011492895864165775630845052609) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082E0AtanSeries_exact : atser q11EdgeS000G009082E0AtanRatio = q11EdgeS000G009082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G009082E0AtanRatio q11EdgeS000G009082E0AtanDown q11EdgeS000G009082E0AtanUp q11EdgeS000G009082E0AtanH0 q11EdgeS000G009082E0AtanP6 q11EdgeS000G009082E0AtanSeries
    q11EdgeS000G009082E0AtanDown_exact q11EdgeS000G009082E0AtanUp_exact q11EdgeS000G009082E0AtanH0_exact q11EdgeS000G009082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082E0AtanDown = N3.frac (7624127725) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G009082E0AtanUp = N3.frac (3812063863) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G009082E0AtanH0 = N3.frac (1789470485564202031656361575581885893672103889025524640702207003354529849426155819345785400010573674048655924201555804965193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4aa4bb2f5d958ec6
  have hBridge7 : q11EdgeS000G009082E0AtanP6 = N3.frac (38572870546914320667246200473890935238986400287334512359999256516670815524982486422072486529527780251562595367431640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c540b8c7e93c6ad1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (7624127725 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7624127725 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G009082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (7624127725 : Int) * (1789470485564202031656361575581885893672103889025524640702207003354529849426155819345785400010573674048655924201555804965193 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (13643151542059244977052593961018539249731889319399825645848359882964439029350029922444293830120830041469470630690580100769820611275925 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanH0) = N3.frac (13643151542059244977052593961018539249731889319399825645848359882964439029350029922444293830120830041469470630690580100769820611275925) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7624127725 : Int) * (38572870546914320667246200473890935238986400287334512359999256516670815524982486422072486529527780251562595367431640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (294084491769565385398692256433900017981735715328615022033225512588136889342379404869958896509461780573645857913792133331298828125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanP6) = N3.frac (294084491769565385398692256433900017981735715328615022033225512588136889342379404869958896509461780573645857913792133331298828125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (294084491769565385398692256433900017981735715328615022033225512588136889342379404869958896509461780573645857913792133331298828125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (294084491769565385398692256433900017981735715328615022033225512588136889342379404869958896509461780573645857913792133331298828125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanP6) / (13 : Rat)) = N3.frac (294084491769565385398692256433900017981735715328615022033225512588136889342379404869958896509461780573645857913792133331298828125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((13643151542059244977052593961018539249731889319399825645848359882964439029350029922444293830120830041469470630690580100769820611275925 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (294084491769565385398692256433900017981735715328615022033225512588136889342379404869958896509461780573645857913792133331298828125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (214416256081437340490197423856155022582879168075004239538835356913898729208142095101661749455609855343016049587979472628953956388273243014453560816126301075775 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanH0) - ((q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanP6) / (13 : Rat))) = N3.frac (214416256081437340490197423856155022582879168075004239538835356913898729208142095101661749455609855343016049587979472628953956388273243014453560816126301075775) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((13643151542059244977052593961018539249731889319399825645848359882964439029350029922444293830120830041469470630690580100769820611275925 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (294084491769565385398692256433900017981735715328615022033225512588136889342379404869958896509461780573645857913792133331298828125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (214416256081437340490197424263756128175496792237591706956220781836584430653602515639712309902767583971553904737742503191067984263346402082969457613306476857025 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanH0) + ((q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanP6) / (13 : Rat))) = N3.frac (214416256081437340490197424263756128175496792237591706956220781836584430653602515639712309902767583971553904737742503191067984263346402082969457613306476857025) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3812063863 : Int) * 1099511627776 - (7624127725 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G009082E0AtanUp - q11EdgeS000G009082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((214416256081437340490197424263756128175496792237591706956220781836584430653602515639712309902767583971553904737742503191067984263346402082969457613306476857025 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (214416256109561173179994198276272937618703427486080827623489506934674575702867489634739578374431421654052903905921384013540736529011492895864165775630845052609 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanH0) + ((q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G009082E0AtanUp - q11EdgeS000G009082E0AtanDown)) = N3.frac (214416256109561173179994198276272937618703427486080827623489506934674575702867489634739578374431421654052903905921384013540736529011492895864165775630845052609) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G009082E0AtanSeries.lo = N3.frac (214416256081437340490197423856155022582879168075004239538835356913898729208142095101661749455609855343016049587979472628953956388273243014453560816126301075775) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95808b2adf3fb52e
  have hBridge52 : q11EdgeS000G009082E0AtanSeries.hi = N3.frac (214416256109561173179994198276272937618703427486080827623489506934674575702867489634739578374431421654052903905921384013540736529011492895864165775630845052609) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b200f3db2dd0f78
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (214416256081437340490197423856155022582879168075004239538835356913898729208142095101661749455609855343016049587979472628953956388273243014453560816126301075775 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (214416256081437340490197423856155022582879168075004239538835356913898729208142095101661749455609855343016049587979472628953956388273243014453560816126301075775 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanH0) - ((q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanP6) / (13 : Rat))) = q11EdgeS000G009082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (214416256109561173179994198276272937618703427486080827623489506934674575702867489634739578374431421654052903905921384013540736529011492895864165775630845052609 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (214416256109561173179994198276272937618703427486080827623489506934674575702867489634739578374431421654052903905921384013540736529011492895864165775630845052609 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanH0) + ((q11EdgeS000G009082E0AtanDown * q11EdgeS000G009082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G009082E0AtanUp - q11EdgeS000G009082E0AtanDown)) = q11EdgeS000G009082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1e5ecf0281d5e385 : q11EdgeS000G009082E0AtanShifted.lo = N3.frac (214416256081437340490197423856155022582879168075004239538835356913898729208142095101661749455609855343016049587979472628953956388273243014453560816126301075775) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6783200c8cab5ff1 : q11EdgeS000G009082E0AtanShifted.hi = N3.frac (214416256109561173179994198276272937618703427486080827623489506934674575702867489634739578374431421654052903905921384013540736529011492895864165775630845052609) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082E0AtanShifted_exact : atanS q11EdgeS000G009082E0AtanReduced = q11EdgeS000G009082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G009082E0AtanReduced q11EdgeS000G009082E0AtanRatio q11EdgeS000G009082E0AtanIndex q11EdgeS000G009082E0AtanSeries q11EdgeS000G009082E0AtanShifted
    q11EdgeS000G009082E0AtanIndex_exact q11EdgeS000G009082E0AtanRatio_exact q11EdgeS000G009082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082E0AtanSeries.lo = N3.frac (214416256081437340490197423856155022582879168075004239538835356913898729208142095101661749455609855343016049587979472628953956388273243014453560816126301075775) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95808b2adf3fb52e
  have hBridge5 : q11EdgeS000G009082E0AtanSeries.hi = N3.frac (214416256109561173179994198276272937618703427486080827623489506934674575702867489634739578374431421654052903905921384013540736529011492895864165775630845052609) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b200f3db2dd0f78
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (214416256081437340490197423856155022582879168075004239538835356913898729208142095101661749455609855343016049587979472628953956388273243014453560816126301075775 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (214416256081437340490197423856155022582879168075004239538835356913898729208142095101661749455609855343016049587979472628953956388273243014453560816126301075775 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G009082E0AtanSeries.lo) = N3.frac (214416256081437340490197423856155022582879168075004239538835356913898729208142095101661749455609855343016049587979472628953956388273243014453560816126301075775) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (214416256109561173179994198276272937618703427486080827623489506934674575702867489634739578374431421654052903905921384013540736529011492895864165775630845052609 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (214416256109561173179994198276272937618703427486080827623489506934674575702867489634739578374431421654052903905921384013540736529011492895864165775630845052609 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G009082E0AtanSeries.hi) = N3.frac (214416256109561173179994198276272937618703427486080827623489506934674575702867489634739578374431421654052903905921384013540736529011492895864165775630845052609) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G009082E0AtanShifted.lo = N3.frac (214416256081437340490197423856155022582879168075004239538835356913898729208142095101661749455609855343016049587979472628953956388273243014453560816126301075775) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e5ecf0281d5e385
  have hBridge17 : q11EdgeS000G009082E0AtanShifted.hi = N3.frac (214416256109561173179994198276272937618703427486080827623489506934674575702867489634739578374431421654052903905921384013540736529011492895864165775630845052609) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6783200c8cab5ff1
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (214416256081437340490197423856155022582879168075004239538835356913898729208142095101661749455609855343016049587979472628953956388273243014453560816126301075775 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (214416256081437340490197423856155022582879168075004239538835356913898729208142095101661749455609855343016049587979472628953956388273243014453560816126301075775 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G009082E0AtanSeries.lo) = q11EdgeS000G009082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (214416256109561173179994198276272937618703427486080827623489506934674575702867489634739578374431421654052903905921384013540736529011492895864165775630845052609 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (214416256109561173179994198276272937618703427486080827623489506934674575702867489634739578374431421654052903905921384013540736529011492895864165775630845052609 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G009082E0AtanSeries.hi) = q11EdgeS000G009082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G009082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b43a2d3a692842c5 : q11EdgeS000G009082E0AtanPositive.lo = N3.frac (4611826268044932068300883951720133129799630208694161111555479905606408866351116938642187462049129747132390439518845389235979107201652201695569450744329971531657093657122561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8bc409b18f6c3805 : q11EdgeS000G009082E0AtanPositive.hi = N3.frac (4611826268047614166007145508318835519740035493590857895271739385755511405659456267197541029674833108142461927310358786605274507469639727397717095257863388478745592588262187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082E0AtanPositive_exact : atanP q11EdgeS000G009082E0AtanMagnitude = q11EdgeS000G009082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G009082E0AtanMagnitude q11EdgeS000G009082E0AtanReduced q11EdgeS000G009082E0AtanShifted q11EdgeS000G009082E0AtanPositive
    q11EdgeS000G009082E0AtanReduced_exact q11EdgeS000G009082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082E0AtanMagnitude = N3.frac (3007990031669836222889) (20857715025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (20857715025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20857715024999999999 rfl
  have hInt7 : (1 : Int) * 20857715025000000000 < (3007990031669836222889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2987132316644836222888 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G009082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G009082E0AtanShifted.lo = N3.frac (214416256081437340490197423856155022582879168075004239538835356913898729208142095101661749455609855343016049587979472628953956388273243014453560816126301075775) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e5ecf0281d5e385
  have hBridge24 : q11EdgeS000G009082E0AtanShifted.hi = N3.frac (214416256109561173179994198276272937618703427486080827623489506934674575702867489634739578374431421654052903905921384013540736529011492895864165775630845052609) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6783200c8cab5ff1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (214416256109561173179994198276272937618703427486080827623489506934674575702867489634739578374431421654052903905921384013540736529011492895864165775630845052609 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4611826268044932068300883951720133129799630208694161111555479905606408866351116938642187462049129747132390439518845389235979107201652201695569450744329971531657093657122561807 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G009082E0AtanShifted.hi) = N3.frac (4611826268044932068300883951720133129799630208694161111555479905606408866351116938642187462049129747132390439518845389235979107201652201695569450744329971531657093657122561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (214416256081437340490197423856155022582879168075004239538835356913898729208142095101661749455609855343016049587979472628953956388273243014453560816126301075775 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4611826268047614166007145508318835519740035493590857895271739385755511405659456267197541029674833108142461927310358786605274507469639727397717095257863388478745592588262187249 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G009082E0AtanShifted.lo) = N3.frac (4611826268047614166007145508318835519740035493590857895271739385755511405659456267197541029674833108142461927310358786605274507469639727397717095257863388478745592588262187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G009082E0AtanPositive.lo = N3.frac (4611826268044932068300883951720133129799630208694161111555479905606408866351116938642187462049129747132390439518845389235979107201652201695569450744329971531657093657122561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b43a2d3a692842c5
  have hBridge46 : q11EdgeS000G009082E0AtanPositive.hi = N3.frac (4611826268047614166007145508318835519740035493590857895271739385755511405659456267197541029674833108142461927310358786605274507469639727397717095257863388478745592588262187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8bc409b18f6c3805
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4611826268044932068300883951720133129799630208694161111555479905606408866351116938642187462049129747132390439518845389235979107201652201695569450744329971531657093657122561807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4611826268044932068300883951720133129799630208694161111555479905606408866351116938642187462049129747132390439518845389235979107201652201695569450744329971531657093657122561807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G009082E0AtanShifted.hi) = q11EdgeS000G009082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4611826268047614166007145508318835519740035493590857895271739385755511405659456267197541029674833108142461927310358786605274507469639727397717095257863388478745592588262187249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4611826268047614166007145508318835519740035493590857895271739385755511405659456267197541029674833108142461927310358786605274507469639727397717095257863388478745592588262187249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G009082E0AtanShifted.lo) = q11EdgeS000G009082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G009082E0AtanValue_exact : atanI q11EdgeS000G009082E0AtanArgument = q11EdgeS000G009082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G009082E0AtanArgument q11EdgeS000G009082E0AtanMagnitude q11EdgeS000G009082E0AtanPositive q11EdgeS000G009082E0AtanValue
    q11EdgeS000G009082E0AtanMagnitude_exact q11EdgeS000G009082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082E0AtanArgument = N3.frac (3007990031669836222889) (20857715025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (20857715025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20857715024999999999 rfl
  have hInt7 : (0 : Int) * 20857715025000000000 ≤ (3007990031669836222889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007990031669836222889 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G009082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G009082E0AtanPositive.lo = N3.frac (4611826268044932068300883951720133129799630208694161111555479905606408866351116938642187462049129747132390439518845389235979107201652201695569450744329971531657093657122561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b43a2d3a692842c5
  have hBridge10 : q11EdgeS000G009082E0AtanPositive.hi = N3.frac (4611826268047614166007145508318835519740035493590857895271739385755511405659456267197541029674833108142461927310358786605274507469639727397717095257863388478745592588262187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8bc409b18f6c3805
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1719484820643 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4611826268044932068300883951720133129799630208694161111555479905606408866351116938642187462049129747132390439518845389235979107201652201695569450744329971531657093657122561807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 616632468028248095628539943131081062118961827669169472035317414191803782251249588022948404172191550049665716411403559421320029870746193343824018515079870400112748749737951232 rfl
  have hInt13 : (4611826268044932068300883951720133129799630208694161111555479905606408866351116938642187462049129747132390439518845389235979107201652201695569450744329971531657093657122561807 : Int) * 1099511627776 < ((1719484820643 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2332365130625386115066342654740903014113010991611027596810179779326003154929721718471389622004215505127568097319115308550883796551441957257919651990188967999887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G009082E0AtanPositive.lo) = N3.frac (1719484820643) 1099511627776 := root129_rdn_cert (1719484820643 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1719484820645 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4611826268047614166007145508318835519740035493590857895271739385755511405659456267197541029674833108142461927310358786605274507469639727397717095257863388478745592588262187249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 616632484240533888384476118015599415807097677757243939921112401121197156325957940874608339093657566645438762706786442293547211879552000901403276874390955705878453218101428223 rfl
  have hInt17 : (4611826268047614166007145508318835519740035493590857895271739385755511405659456267197541029674833108142461927310358786605274507469639727397717095257863388478745592588262187249 : Int) * 1099511627776 ≤ (1719484820645 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2332365114413100322310406479856384660424875141522953128924384792396609780855013365619729687082749488531795051023732425678656614542636149700340393630877882694121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G009082E0AtanPositive.hi) = N3.frac (1719484820645) 1099511627776 := root129_rup_cert (1719484820645 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G009082E0AtanValue.lo = N3.frac (1719484820643) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G009082E0AtanValue.hi = N3.frac (1719484820645) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1719484820643 : Int) * 1099511627776 = (1719484820643 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G009082E0AtanPositive.lo) = q11EdgeS000G009082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1719484820645 : Int) * 1099511627776 = (1719484820645 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G009082E0AtanPositive.hi) = q11EdgeS000G009082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G009082E0 : EV := ⟨⟨((-73455995159 : Rat) / 274877906944), ((-9181999387 : Rat) / 34359738368)⟩, ⟨((965480598365 : Rat) / 1099511627776), ((1930961196939 : Rat) / 2199023255552)⟩, ⟨((1719484820643 : Rat) / 1099511627776), ((1719484820645 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G009082E0AtU_exact : edge q11EdgeS000G009082E0U q11EdgeS000G009082Y = q11EdgeS000G009082E0 := by
  refine q11Edge082_exact q11EdgeS000G009082E0U q11EdgeS000G009082Y q11EdgeS000G009082E0LogArgument q11EdgeS000G009082E0AtanArgument q11EdgeS000G009082E0LogValue q11EdgeS000G009082E0AtanValue q11EdgeS000G009082E0
    q11EdgeS000G009082E0LogArgument_exact q11EdgeS000G009082E0AtanArgument_exact q11EdgeS000G009082E0LogValue_exact q11EdgeS000G009082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082E0U = N3.frac (3007990031669836222889) (1250066367045031805000) := rfl
  have hBridge5 : q11EdgeS000G009082Y = N3.frac (4171543005000000) (250013273409006361) := rfl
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
  have hInt17 : 0 < (1250066367045031805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250066367045031804999 rfl
  have hInt18 : (0 : Int) * 1250066367045031805000 ≤ (3007990031669836222889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007990031669836222889 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G009082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250013273409006361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250013273409006360 rfl
  have hInt22 : (0 : Int) * 250013273409006361 ≤ (4171543005000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4171543005000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G009082E0LogValue.lo = N3.frac (965480598365) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G009082E0LogValue.hi = N3.frac (1930961196939) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (965480598365 : Int) * (1099511627776 : Int) = (965480598365 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082E0LogValue.lo) = N3.frac (965480598365) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1930961196939 : Int) * (2199023255552 : Int) = (1930961196939 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082E0LogValue.hi) = N3.frac (1930961196939) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G009082E0AtanValue.lo = N3.frac (1719484820643) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G009082E0AtanValue.hi = N3.frac (1719484820645) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((965480598365 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-134031029411 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082E0LogValue.lo) - (1 : Rat)) = N3.frac (-134031029411) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3007990031669836222889 : Int) * (-134031029411 : Int) * (1374462506057713603009241415680000 : Int) = (-403164000402734640231588710388379 : Int) * 1250066367045031805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082E0LogValue.lo) - (1 : Rat))) = N3.frac (-403164000402734640231588710388379) (1374462506057713603009241415680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4171543005000000 : Int) * (1719484820643 : Int) * (4295195331430355009403879424 : Int) = (112076638683702910190859375 : Int) * 250013273409006361 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G009082Y * q11EdgeS000G009082E0AtanValue.lo) = N3.frac (112076638683702910190859375) (4295195331430355009403879424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-403164000402734640231588710388379 : Int) * 4295195331430355009403879424 + (112076638683702910190859375 : Int) * 1374462506057713603009241415680000) * (1374462506057713603009241415680000 : Int) = (-367299476023949708970513710388379 : Int) * 1374462506057713603009241415680000 * 4295195331430355009403879424 := rfl
  have hBridge57 : ((q11EdgeS000G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082E0AtanValue.lo)) = N3.frac (-367299476023949708970513710388379) (1374462506057713603009241415680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1930961196939 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-268062058613 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082E0LogValue.hi) - (1 : Rat)) = N3.frac (-268062058613) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748925012115427206018482831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3007990031669836222889 : Int) * (-268062058613 : Int) * (2748925012115427206018482831360000 : Int) = (-806328000176799363844181650192957 : Int) * 1250066367045031805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082E0LogValue.hi) - (1 : Rat))) = N3.frac (-806328000176799363844181650192957) (2748925012115427206018482831360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4171543005000000 : Int) * (1719484820645 : Int) * (4295195331430355009403879424 : Int) = (112076638683833270909765625 : Int) * 250013273409006361 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G009082Y * q11EdgeS000G009082E0AtanValue.hi) = N3.frac (112076638683833270909765625) (4295195331430355009403879424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748925012115427206018482831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748925012115427206018482831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-806328000176799363844181650192957 : Int) * 4295195331430355009403879424 + (112076638683833270909765625 : Int) * 2748925012115427206018482831360000) * (2748925012115427206018482831360000 : Int) = (-734598951419146070461931650192957 : Int) * 2748925012115427206018482831360000 * 4295195331430355009403879424 := rfl
  have hBridge77 : ((q11EdgeS000G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082E0AtanValue.hi)) = N3.frac (-734598951419146070461931650192957) (2748925012115427206018482831360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374462506057713603009241415680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-293823980636 : Int) * 1374462506057713603009241415680000 ≤ (-367299476023949708970513710388379 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 444845518090142153757511328464896 rfl
  have hInt80 : (-367299476023949708970513710388379 : Int) * 1099511627776 < ((-293823980636 : Int)+1) * 1374462506057713603009241415680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 929616987967571449251730087215103 rfl
  have hBridge81 : (rdn ((q11EdgeS000G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082E0AtanValue.lo))) = N3.frac (-293823980636) 1099511627776 := root129_rdn_cert (-293823980636 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748925012115427206018482831360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-293823980384 : Int)-1) * 2748925012115427206018482831360000 < (-734598951419146070461931650192957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2231129551557592444067927312826367 rfl
  have hInt84 : (-734598951419146070461931650192957 : Int) * 1099511627776 ≤ (-293823980384 : Int) * 2748925012115427206018482831360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517795460557834761950555518533632 rfl
  have hBridge85 : (rup ((q11EdgeS000G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082E0AtanValue.hi))) = N3.frac (-293823980384) 1099511627776 := root129_rup_cert (-293823980384 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G009082E0.g.lo = N3.frac (-73455995159) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-293823980636 : Int) * 274877906944 = (-73455995159 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082E0AtanValue.lo))) = q11EdgeS000G009082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G009082E0.g.hi = N3.frac (-9181999387) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-293823980384 : Int) * 34359738368 = (-9181999387 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082E0AtanValue.hi))) = q11EdgeS000G009082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G009082E0.l.lo = N3.frac (965480598365) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (965480598365 : Int) * 1099511627776 = (965480598365 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082E0LogValue.lo) = q11EdgeS000G009082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G009082E0.l.hi = N3.frac (1930961196939) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1930961196939 : Int) * 2199023255552 = (1930961196939 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082E0LogValue.hi) = q11EdgeS000G009082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G009082E0.a.lo = N3.frac (1719484820643) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1719484820643 : Int) * 1099511627776 = (1719484820643 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G009082E0AtanValue.lo = q11EdgeS000G009082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G009082E0.a.hi = N3.frac (1719484820645) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1719484820645 : Int) * 1099511627776 = (1719484820645 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G009082E0AtanValue.hi = q11EdgeS000G009082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G009082E0_exact : edge (q11EdgeS000G009082X) q11EdgeS000G009082Y = q11EdgeS000G009082E0 := by
  rw [q11EdgeS000G009082E0U_exact]
  exact q11EdgeS000G009082E0AtU_exact

end Li2Lean.P0.Q11Data
end
